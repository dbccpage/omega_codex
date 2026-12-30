import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine.TranslateCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eps_add_pow_prime_pow (hE : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isCompatibleRootsOfUnity p (eps p)) (n k : ℕ) : eps p (n + k) ^ p ^ k = eps p n := by
  induction k with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, hE.2.2, ih]

theorem torsion_eps_pow_prime_pow_eq_one_of_le (hE : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isCompatibleRootsOfUnity p (eps p)) {n k : ℕ} (hnk : n ≤ k) : eps p n ^ p ^ k = 1 := by
  have e : k = n + (k - n) := by omega
  have h0 := eps_add_pow_prime_pow hE 0 n
  rw [zero_add, hE.1] at h0
  rw [e, pow_add, pow_mul, h0, one_pow]

theorem eps_ne_of_lt (hE : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isCompatibleRootsOfUnity p (eps p)) {n m : ℕ} (hnm : n < m) : eps p n ≠ eps p m := by
  intro h
  have h1 := eps_add_pow_prime_pow hE 1 (m - 1)
  rw [show 1 + (m - 1) = m by omega, ← h, torsion_eps_pow_prime_pow_eq_one_of_le hE (by omega : n ≤ m - 1)] at h1
  exact hE.2.1 h1.symm

theorem eps_injective (hE : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isCompatibleRootsOfUnity p (eps p)) : Function.Injective (eps p) := by
  intro n m h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact eps_ne_of_lt hE hlt h
  · exact eps_ne_of_lt hE hgt h.symm

variable {h : ℕ}

theorem evZ_update_mul_eps_eq_tsum (hE : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isCompatibleRootsOfUnity p (eps p)) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
    (g : padicIntMvPowerSeries p h) (i : Fin h) (n : ℕ) :
    evZ p (Function.update ζ i (ζ i * eps p n)) (iA p g) =
      ∑' m : ℕ, coeff (Finsupp.single i m) (shift p ζ (iA p g)) * (eps p n - 1) ^ m := by
  classical
  have hη : IsPrimePowerTorsionPoint p (Function.update (1 : Fin h → ℂ_[p]) i (eps p n)) := ⟨n, fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, torsion_eps_pow_prime_pow_eq_one_of_le hE le_rfl]
    · rw [Function.update_of_ne hj, Pi.one_apply, one_pow]⟩
  have e : Function.update ζ i (ζ i * eps p n) = Function.update (1 : Fin h → ℂ_[p]) i (eps p n) * ζ := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.mul_apply, Function.update_self, Function.update_self, mul_comm]
    · rw [Pi.mul_apply, Function.update_of_ne hj, Function.update_of_ne hj, Pi.one_apply, one_mul]
  rw [e, ← constantCoeff_shift₂, ← shift_shift_eq_shift_mul hη hζ (Hd_iA g), constantCoeff_shift₂, evZ_update_one_eq_tsum]

theorem hasSum_coeff_shift_on_line {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : padicIntMvPowerSeries p h) (i : Fin h) {w : ℂ_[p]}
    (hw : ‖w - 1‖ < 1) : HasSum (fun m : ℕ => coeff (Finsupp.single i m) (shift p ζ (iA p g)) * (w - 1) ^ m)
      (∑' m : ℕ, coeff (Finsupp.single i m) (shift p ζ (iA p g)) * (w - 1) ^ m) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_coeff_shift_iA_le_one hζ g _)

end
end AbsoluteGrothendieck.TransportRankOne.Res
