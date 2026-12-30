import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.FoxDerivative.Kernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem C_prime_pow_mul_mem_mm_pow (k : ℕ) {h : ℕ} (b : ℤ_[p]) :
    (C ((p : ℤ_[p]) ^ k * b) : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h ^ k := by
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) k)

theorem exists_nat_add_prime_pow_mul (K : ℕ) (a : ℤ_[p]) : ∃ (n : ℕ) (b : ℤ_[p]), a = n + (p : ℤ_[p]) ^ K * b := by
  refine ⟨(PadicInt.toZModPow K a).val, ?_⟩
  have : a - ((PadicInt.toZModPow K a).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ K} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨b, by rw [mul_comm, hb]; ring⟩

theorem exists_norm_prime_pow_mul_lt (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ b : ℤ_[p], ‖(p : ℤ_[p]) ^ K * b‖ < ε := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  refine ⟨K, fun b => lt_of_le_of_lt ?_ hK⟩
  rw [norm_mul, PadicInt.norm_p_pow, inv_pow]
  calc (p : ℝ) ^ (-(K : ℤ)) * ‖b‖ ≤ (p : ℝ) ^ (-(K : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (by positivity)
    _ = ((p : ℝ) ^ K)⁻¹ := by rw [mul_one, zpow_neg, zpow_natCast]

end
end AbsoluteGrothendieck.TowerFormsPoints.CU
