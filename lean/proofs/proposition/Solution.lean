-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.RandomWalks.RenewalMinorantMaximalityRefutation

open D5.S3.StatisticalMechanics.RandomWalks.RenewalMinorantMaximalityRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  have renewal_eq (k : ℕ) (p : Fin (k - 1) → ℝ) (n : ℕ) :
      NikolovSavovRenewal.renewal p n = renewal p n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [NikolovSavovRenewal.renewal, renewal]
      | succ n =>
        rw [NikolovSavovRenewal.renewal, renewal] <;>
          (apply Finset.sum_congr rfl
           intro l _
           have hlt : (n + 1) - (l.val + 1) < n + 1 := by omega
           rw [ih _ hlt] <;> rfl)
  intro k hk
  simpa only [NikolovSavovRenewal.minorantClass, minorantClass,
    NikolovSavovRenewal.polynomialLE, polynomialLE, NikolovSavovRenewal.Ak, Ak,
    NikolovSavovRenewal.Q, Q, renewal_eq] using h k hk
