import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.Main

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount
open NumberField IsDedekindDomain Rat.HeightOneSpectrum WithZero
noncomputable section

theorem valuation_eq_of_isEquiv_of_uniformizer {K : Type} [Field K] {v w : Valuation K (WithZero (Multiplicative ℤ))} (h : v.IsEquiv w) {t : K}
    (h1 : v t = exp (-1 : ℤ)) (h2 : w t = exp (-1 : ℤ)) (x : K) : v x = w x := by
  by_cases hx : w x = 0
  · rw [hx, (h.eq_zero).2 hx]
  have e : ∀ u : Valuation K (WithZero (Multiplicative ℤ)), u t = exp (-1 : ℤ) →
      (u (x * t ^ log (w x)) = 1 ↔ u x = w x) := fun u hu => by
    rw [map_mul, map_zpow₀, hu, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one, exp_neg, exp_log hx,
      mul_inv_eq_one₀ hx]
  exact (e v h1).1 ((h.eq_one_iff_eq_one).2 ((e w h2).2 rfl))

theorem asIdeal_eq_span_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) : v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at h
  exact h.symm

theorem padic_mulValuation_norm_comparison {p : ℕ} [Fact p.Prime] (z : ℚ_[p]) :
    (Padic.mulValuation z ≤ 1 → ‖z‖ ≤ 1) ∧ (‖z‖ < 1 → Padic.mulValuation z < 1) := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : Padic.mulValuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  rw [Padic.norm_eq_zpow_log_mulValuation hz, zpow_le_one_iff_right₀ hp, zpow_lt_one_iff_right₀ hp,
    log_le_iff_le_exp h0, log_lt_iff_lt_exp h0, exp_zero]
  exact ⟨id, id⟩

theorem oddPrimesDensityOne_degreeOne : OddPrimesDensityOne := by
  refine ⟨{v | natGenerator v = 2}ᶜ, DegreeOnePrimeRigidity.In.in_den DegreeOnePrimeRigidity.Z.z_main ?_, fun v hv => ?_⟩
  · refine Set.Subsingleton.finite fun v hv v' hv' => primesEquiv.injective (Subtype.ext ?_)
    exact hv.trans hv'.symm
  have hp : Fact (natGenerator v).Prime := ⟨prime_natGenerator v⟩
  refine ⟨natGenerator v, hp, hv, ⟨fun c => ?_, fun z hz => ?_⟩, ?_⟩
  · have h1 : v.valuation ℚ (natGenerator v : ℚ) = exp (-1 : ℤ) := by
      rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_singleton (Nat.cast_ne_zero.2 hp.out.ne_zero) (asIdeal_eq_span_natGenerator v)
    rw [valuation_eq_of_isEquiv_of_uniformizer (valuation_equiv_padicValuation v) h1 (@Rat.padicValuation_self (natGenerator v) hp) c]
    exact DFunLike.congr_fun Padic.comap_mulValuation_eq_padicValuation c
  · let y : ℤ_[natGenerator v] := ⟨z, (padic_mulValuation_norm_comparison z).1 hz⟩
    refine ⟨(y.zmodRepr : ℕ), (padic_mulValuation_norm_comparison _).2 ?_⟩
    have h := PadicInt.norm_sub_zmodRepr_lt_one y
    have e : (((y.zmodRepr : ℕ) : 𝓞 ℚ) : ℚ) = (y.zmodRepr : ℕ) := map_natCast (algebraMap (𝓞 ℚ) ℚ) _
    rw [e, map_natCast]
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
    exact h
  · conv_lhs => rw [asIdeal_eq_span_natGenerator v]
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount
