import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.NormInjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.PrincipalUnitApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem lo_conj₂ {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] (y g : Ω ≃ₐ[ℚ] Ω) (h : Lo p g) : Lo p (y⁻¹ * g * y) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨y⁻¹ • w, Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ y⁻¹), h.imp (fun a => ⟨?_, ?_⟩) fun a => ?_⟩
  · have := Ideal.smul_mem_pointwise_smul y⁻¹ _ _ a.1
    rwa [show y⁻¹ • (p : 𝓞 Ω) = p from map_natCast (MulSemiringAction.toRingHom _ _ y⁻¹) p] at this
  · rw [mul_smul, mul_smul, smul_inv_smul, a.2]
  · rw [gal_inertia]
    exact ⟨g, a, by simp⟩

theorem LV_of_XF : LocallyTrivialCyclotomicMaps → NoNewWeightOnePart := by
  intro hF p _ Ω _ _ _ hp2 U
  obtain ⟨γ, hγU, hγ⟩ : ∃ γ ∈ U, ¬ IsOfFinOrder (cy p ℚ Ω γ) := by
    obtain ⟨u, hu, H⟩ := places_lemma_three_holds p ℚ Ω U.toOpenSubgroup
    obtain ⟨v, hv, hp⟩ := gal_place ℚ p
    obtain ⟨w, hw, rfl⟩ := gal_over ℚ Ω v
    obtain ⟨g, a, -, rfl⟩ := H w hw (by simpa [Ideal.mem_comap] using hp)
    exact ⟨g, a, hu⟩
  have hE := hF p Ω hp2 U γ⁻¹ (inv_mem hγU) (by simpa using hγ)
  set N := U.toSubgroup ⊓ (cy p ℚ Ω).ker with hN
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hι : Function.Injective ι := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have hιc : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have hc0 : ι (cy p ℚ Ω γ) ≠ 0 := (((cy p ℚ Ω γ).isUnit).map ι).ne_zero
  obtain ⟨M, hM, HM⟩ := norm_sum_pow_injective_of_finite_eigenvalues (twistedConjOp N (ι (cy p ℚ Ω γ)) γ) (finiteRankAdditiveVanishing N fun g => Lo p g.1) (finiteRankAdditiveVanishing_stable N _ γ (Lo p) (lo_conj₂ γ))
    ((hE.image (ι (cy p ℚ Ω γ) * ·)).subset (by
      rintro ψ ⟨f, ⟨a, b⟩, c, d⟩
      refine ⟨ψ / ι (cy p ℚ Ω γ), ⟨f, a, c, fun w g hw h => b g ⟨w, hw, h⟩, fun g g' h => ?_⟩, by field_simp⟩
      have h1 : ι (cy p ℚ Ω γ) * f (normalConj N γ g) = ψ * f g := congrFun d g
      rw [show g' = normalConj N γ g from Subtype.ext (by rw [h, inv_inv]; rfl), div_mul_eq_mul_div, ← h1]
      field_simp)) p (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨r₀, H⟩ := principal_unit_eq_pow_mod_succ hp2 (cy p ℚ Ω γ ^ M) fun h => hγ (h.of_pow hM.ne')
  refine ⟨r₀, fun r hr d hd hd1 f hf Hf g hg hg1 => ?_⟩
  obtain ⟨k, hk⟩ := H r hr _ hd1
  have := HM k (fun x => ι (f x.1)) ⟨⟨by simp, ?_, fun x _ y _ => ?_, Submodule.span ℚ_[p] {1}, inferInstance, fun x _ => ?_⟩, fun x hx => ?_⟩ ?_
  · exact hι ((congrFun this ⟨g, hg, hg1⟩).trans (map_zero ι).symm)
  · exact (hιc.comp (hf.comp_continuous continuous_subtype_val fun x => x.2)).continuousOn
  · simp only [← map_add]
    exact congrArg ι ((Hf _ x.2.1 x.2.2).1 _ y.2.1 y.2.2)
  · exact Submodule.mem_span_singleton.2 ⟨_, (Algebra.algebraMap_eq_smul_one _).symm⟩
  · simp only [(Hf _ x.2.1 x.2.2).2.1 hx, map_zero]
  · funext x
    have h0 := congrArg ι (Hf _ x.2.1 x.2.2).2.2.2
    rw [map_sum, map_zero] at h0
    rw [Finset.sum_apply, Pi.zero_apply, ← h0]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [twistedConjOp_pow_apply, ← map_pow, ← map_mul]
    refine congrArg ι ?_
    have hx := (normalConj N (d ^ e) x).2
    have h1 := (Hf _ hx.1 hx.2).2.2.1 ((γ ^ (M * k * e))⁻¹ * d ^ e) (mul_mem (inv_mem (pow_mem hγU _)) (pow_mem hd _)) (by
      have : Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom (cy p ℚ Ω ((γ ^ (M * k * e))⁻¹ * d ^ e)) = 1 := by
        simp only [map_mul, map_inv, map_pow, pow_mul] at hk ⊢
        rw [hk, inv_mul_cancel]
      exact congrArg Units.val this)
    have h2 : (γ ^ (M * k * e))⁻¹ * d ^ e * (normalConj N (d ^ e) x).1 * ((γ ^ (M * k * e))⁻¹ * d ^ e)⁻¹ = (normalConj N (γ ^ (M * k * e)) x).1 := by
      simp [normalConj, mul_assoc]
    rw [← h2, h1, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← map_pow, ← map_mul, mul_inv_cancel_left]
    rfl
end ProPGrothendieck.KummerCharacters₂.E
