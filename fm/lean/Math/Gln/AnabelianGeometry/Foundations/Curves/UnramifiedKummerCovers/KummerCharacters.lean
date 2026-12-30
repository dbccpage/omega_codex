import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.CountStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdR1CntK_holds : KummerRadicalsOfExponentExtension := by
  intro κ κ₁ _ _ _ l hl hζex hfd hgal hcomm hexp
  classical
  obtain ⟨ζ, hζ⟩ := hζex
  haveI : NeZero l := ⟨hl.ne_zero⟩
  letI cG : CommGroup (κ₁ ≃ₐ[κ] κ₁) := { (inferInstance : Group (κ₁ ≃ₐ[κ] κ₁)) with mul_comm := hcomm }
  haveI hR : HasEnoughRootsOfUnity κ l := ⟨⟨ζ, hζ⟩, inferInstance⟩
  haveI : HasEnoughRootsOfUnity κ (Monoid.exponent (κ₁ ≃ₐ[κ] κ₁)) :=
    HasEnoughRootsOfUnity.of_dvd κ (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)
  have hcard : Nat.card ((κ₁ ≃ₐ[κ] κ₁) →* κˣ) = Module.finrank κ κ₁ := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact IsGalois.card_aut_eq_finrank κ κ₁
  have key : ∀ χ : (κ₁ ≃ₐ[κ] κ₁) →* κˣ, ∃ z : κ₁ˣ, ∀ σ : κ₁ ≃ₐ[κ] κ₁,
      σ (z : κ₁) = algebraMap κ κ₁ (χ σ : κ) * z := by
    intro χ
    let f : (κ₁ ≃ₐ[κ] κ₁) → κ₁ˣ := fun σ => Units.map (algebraMap κ κ₁).toMonoidHom (χ σ)
    have hf : groupCohomology.IsMulCocycle₁ f := by
      intro σ τ
      apply Units.ext
      simp only [f, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul,
        Units.val_mul, AlgEquiv.smul_units_def, AlgEquiv.commutes]
      ring
    obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
    refine ⟨β, fun σ => ?_⟩
    have h := hβ σ
    rw [div_eq_iff_eq_mul] at h
    have h2 := congrArg Units.val h
    simpa [f, AlgEquiv.smul_units_def] using h2
  choose z hz using key
  have hfix : ∀ χ, ∃ y : κˣ, algebraMap κ κ₁ (y : κ) = (z χ : κ₁) ^ l := by
    intro χ
    have hmem : ((z χ : κ₁) ^ l) ∈ Set.range (algebraMap κ κ₁) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      intro σ
      rw [map_pow, hz χ σ, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
        hexp σ, map_one, Units.val_one, map_one, one_mul]
    obtain ⟨y0, hy0⟩ := hmem
    have hyp525 : y0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hy0
      exact (pow_ne_zero l (z χ).ne_zero) hy0.symm
    exact ⟨Units.mk0 y0 hyp525, hy0⟩
  choose y hy using hfix
  have hζ' : IsPrimitiveRoot (algebraMap κ κ₁ ζ) l := hζ.map_of_injective (algebraMap κ κ₁).injective
  have hinj : ∀ χ χ', y χ * (y χ')⁻¹ ∈ twPow κ l → χ = χ' := by
    intro χ χ' hmem
    obtain ⟨c, hc⟩ := hmem
    have hc' : (c : κ) ^ l * (y χ' : κ) = (y χ : κ) := by
      have h := congrArg Units.val hc
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at h
      rw [h, mul_assoc, Units.inv_mul, mul_one]
    have ha : (z χ : κ₁) ≠ 0 := (z χ).ne_zero
    have hb : (z χ' : κ₁) ≠ 0 := (z χ').ne_zero
    have hcc : algebraMap κ κ₁ (c : κ) ≠ 0 := (map_ne_zero _).2 c.ne_zero
    have hw : ((z χ : κ₁) / ((z χ' : κ₁) * algebraMap κ κ₁ (c : κ))) ^ l = 1 := by
      rw [div_pow, mul_pow, ← hy χ, ← hy χ', ← map_pow, ← map_mul, mul_comm (y χ' : κ), hc',
        div_self ((map_ne_zero _).2 (y χ).ne_zero)]
    obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
    apply MonoidHom.ext
    intro σ
    have h1 : σ ((z χ : κ₁) / ((z χ' : κ₁) * algebraMap κ κ₁ (c : κ))) =
        (z χ : κ₁) / ((z χ' : κ₁) * algebraMap κ κ₁ (c : κ)) := by
      rw [← hi, map_pow, AlgEquiv.commutes]
    rw [map_div₀, map_mul, hz χ σ, hz χ' σ, AlgEquiv.commutes] at h1
    have h2 := (div_eq_div_iff (mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (χ' σ).ne_zero) hb) hcc)
      (mul_ne_zero hb hcc)).1 h1
    have h3 : algebraMap κ κ₁ (χ σ : κ) * ((z χ : κ₁) * (z χ' : κ₁) * algebraMap κ κ₁ (c : κ)) =
        algebraMap κ κ₁ (χ' σ : κ) * ((z χ : κ₁) * (z χ' : κ₁) * algebraMap κ κ₁ (c : κ)) := by
      linear_combination h2
    have h4 := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hcc) h3
    exact Units.ext ((algebraMap κ κ₁).injective h4)
  have hpos : Module.finrank κ κ₁ ≠ 0 := Module.finrank_pos.ne'
  haveI : Finite ((κ₁ ≃ₐ[κ] κ₁) →* κˣ) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpos)
  let e : ((κ₁ ≃ₐ[κ] κ₁) →* κˣ) ≃ Fin (Module.finrank κ κ₁) :=
    (Finite.equivFin _).trans (finCongr hcard)
  exact ⟨fun i => y (e.symm i), fun i j h => e.symm.injective (hinj _ _ h),
    fun i => ⟨z (e.symm i), (hy _).symm⟩⟩

end G
end PadicSections
