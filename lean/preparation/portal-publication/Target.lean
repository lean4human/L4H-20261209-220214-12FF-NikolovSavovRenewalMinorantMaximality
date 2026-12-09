import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Finset MvPolynomial

/-- The simplex A_k of equation (2.6), with zero-based coordinates. -/
def NikolovSavovRenewal.Ak (k : ℕ) : Set (Fin (k - 1) → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

/-- The masses p_l, with p_k the remaining mass; l is one-based. -/
noncomputable def NikolovSavovRenewal.stepMass {k : ℕ} (p : Fin (k - 1) → ℝ) (l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l < k then p ⟨l - 1, by omega⟩
  else if l = k then 1 - ∑ i, p i else 0

/-- Equation (2.2): u_0 = 1 and u_n = sum from l = 1 to min(n,k) of p_l u_(n-l). -/
noncomputable def NikolovSavovRenewal.renewal {k : ℕ} (p : Fin (k - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ l : Fin (min (n + 1) k),
      NikolovSavovRenewal.stepMass p (l.val + 1) * NikolovSavovRenewal.renewal p ((n + 1) - (l.val + 1))
termination_by n => n
decreasing_by have _h := l.isLt; omega

/-- The pointwise ordering P ≺ P' on A_k, as in §2. -/
def NikolovSavovRenewal.polynomialLE {k : ℕ} (P P' : MvPolynomial (Fin (k - 1)) ℝ) : Prop :=
  ∀ p ∈ NikolovSavovRenewal.Ak k, eval p P ≤ eval p P'

/-- Equation (2.7), interpreting P ≺ m_k as a lower bound at every positive time. -/
def NikolovSavovRenewal.minorantClass (k : ℕ) : Set (MvPolynomial (Fin (k - 1)) ℝ) :=
  {P | P.totalDegree ≤ k - 1 ∧ ∀ p ∈ NikolovSavovRenewal.Ak k, ∀ n : ℕ, 1 ≤ n → eval p P ≤ NikolovSavovRenewal.renewal p n}

/-- Equation (2.5): the product of the first k-1 partial sums. -/
noncomputable def NikolovSavovRenewal.Q (k : ℕ) : MvPolynomial (Fin (k - 1)) ℝ :=
  ∏ j : Fin (k - 1), ∑ l : Fin (k - 1), if l ≤ j then X l else 0

/-- The maximality clause of Nikolov–Savov Conjecture 3.7, with maximal as in (2.8). -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k → NikolovSavovRenewal.Q k ∈ NikolovSavovRenewal.minorantClass k ∧
    ∀ P ∈ NikolovSavovRenewal.minorantClass k, NikolovSavovRenewal.polynomialLE (NikolovSavovRenewal.Q k) P → P = NikolovSavovRenewal.Q k
