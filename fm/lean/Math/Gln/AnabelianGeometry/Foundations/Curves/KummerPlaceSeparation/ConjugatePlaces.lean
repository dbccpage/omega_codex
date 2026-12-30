import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UnitResidue

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F'] [Algebra E F']
  [IsScalarTower E F F']

theorem place_eq_or_exists_kummer_conjugate [IsAlgClosed E] (P : HPlace E F) (hP : P.deg = 1) (P₁ P₂ : HPlace E F')
    (hP₁ : P₁.deg = 1) (hP₂ : P₂.deg = 1) (h₁ : P₁.1.comap (algebraMap F F') = P.1)
    (h₂ : P₂.1.comap (algebraMap F F') = P.1) {t : F} (ht0 : t ≠ 0) (htu : P.1.valuation t < 1)
    (htmax : ∀ a : F, P.1.valuation a < 1 → P.1.valuation a ≤ P.1.valuation t)
    (hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.1.valuation a = P.1.valuation t ^ n)
    {l : ℕ} (hl : 0 < l) {ζ : E} (hζ : IsPrimitiveRoot ζ l) {f : F} {k₀ : ℤ}
    (hf : P.1.valuation f = P.1.valuation t ^ ((l : ℤ) * k₀)) {y : F'}
    (hy : y ^ l = algebraMap F F' f) (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤)
    (hdeg : Module.finrank F F' = l) :
    P₁ = P₂ ∨ ∃ (ξ : E) (σ : F' ≃ₐ[F] F'), ξ ^ l = 1 ∧ ξ ≠ 1 ∧
      σ y = algebraMap E F' ξ * y ∧ ∀ x, x ∈ P₁.1 ↔ σ x ∈ P₂.1 := by
  have hvt : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  set g : F := t ^ k₀ with hgdef
  have hg0 : g ≠ 0 := zpow_ne_zero _ ht0
  set u : F := f / g ^ l with hudef
  have hu1 : P.1.valuation u = 1 := by
    rw [hudef, map_div₀, map_pow, hgdef, map_zpow₀, hf, ← zpow_natCast, ← zpow_mul, mul_comm k₀,
      div_self (zpow_ne_zero _ hvt)]
  have huP : u ∈ P.1 := (P.1.valuation_le_one_iff _).1 hu1.le
  obtain ⟨c, hc⟩ := PadicSections.V.TowAbB_deg1 hP huP
  set z : F' := y / algebraMap F F' g with hzdef
  have hg0' : algebraMap F F' g ≠ 0 := (map_ne_zero_iff _ (algebraMap F F').injective).2 hg0
  have hz : z ^ l = algebraMap F F' u := by
    rw [hzdef, div_pow, hy, hudef, map_div₀, map_pow]
  have hzgen : IntermediateField.adjoin F ({z} : Set F') = ⊤ := by
    refine adjoin_eq_top_of_generator_mem hgen ?_
    have : y = z * algebraMap F F' g := by rw [hzdef]; field_simp
    rw [this]
    exact mul_mem (IntermediateField.mem_adjoin_simple_self F z)
      (IntermediateField.algebraMap_mem _ _)
  obtain ⟨w₁, hw₁, hz₁⟩ := exists_pow_eq_and_valuation_sub_lt_one P P₁ hP₁ h₁ hl hu1 hc hz
  obtain ⟨w₂, hw₂, hz₂⟩ := exists_pow_eq_and_valuation_sub_lt_one P P₂ hP₂ h₂ hl hu1 hc hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu1] at hc
    exact lt_irrefl _ hc
  have hw₁0 : w₁ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne'] at hw₁; exact hc0 hw₁.symm
  have hw₂0 : w₂ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne'] at hw₂; exact hc0 hw₂.symm
  have huw : ∀ w : E, w ^ l = c → P.1.valuation (u - algebraMap E F (w ^ l)) < 1 := by
    intro w hw; rw [hw]; exact hc
  by_cases hww : w₁ = w₂
  · left
    subst hww
    apply Subtype.ext
    exact le_antisymm
      (valuationSubring_le_of_root_sub_const_lt_one P ht0 htu htmax hdisc hl hζ hw₁0 hu1 (huw w₁ hw₁) hz hzgen P₁.1 P₂.1 h₁ h₂
        hz₁ hz₂)
      (valuationSubring_le_of_root_sub_const_lt_one P ht0 htu htmax hdisc hl hζ hw₁0 hu1 (huw w₁ hw₁) hz hzgen P₂.1 P₁.1 h₂ h₁
        hz₂ hz₁)
  right
  set ξ : E := w₁ / w₂ with hξdef
  have hξl : ξ ^ l = 1 := by rw [hξdef, div_pow, hw₁, hw₂, div_self hc0]
  have hξ1 : ξ ≠ 1 := by
    intro h; rw [hξdef, div_eq_one_iff_eq hw₂0] at h; exact hww h
  have hξF : (algebraMap E F ξ) ^ l = 1 := by rw [← map_pow, hξl, map_one]
  obtain ⟨σ, hσ⟩ := exists_algEquiv_root_eq_rootOfUnity_mul hl hy hgen hdeg hξF
  have hσy : σ y = algebraMap E F' ξ * y := by rw [hσ, ← IsScalarTower.algebraMap_apply]
  refine ⟨ξ, σ, hξl, hξ1, hσy, ?_⟩
  set Q' : ValuationSubring F' := P₂.1.comap (σ.toRingEquiv : F' →+* F')
  have hQ' : Q'.comap (algebraMap F F') = P.1 := by
    ext x
    change σ (algebraMap F F' x) ∈ P₂.1 ↔ x ∈ P.1
    rw [AlgEquiv.commutes]
    rw [← h₂]; rfl
  have hσz : σ z = algebraMap E F' ξ * z := by
    rw [hzdef, map_div₀, AlgEquiv.commutes, hσy, mul_div_assoc]
  have hzQ' : Q'.valuation (z - algebraMap E F' w₁) < 1 := by
    rw [comap_ringEquiv_valuation_lt_one_iff P₂.1 σ.toRingEquiv]
    change P₂.1.valuation (σ (z - algebraMap E F' w₁)) < 1
    have e : σ (z - algebraMap E F' w₁) = algebraMap E F' ξ * (z - algebraMap E F' w₂) := by
      have hσw : σ (algebraMap E F' w₁) = algebraMap E F' w₁ := by
        rw [IsScalarTower.algebraMap_apply E F F' w₁, AlgEquiv.commutes]
      rw [map_sub, hσz, hσw, mul_sub, ← map_mul, hξdef, div_mul_cancel₀ _ hw₂0]
    rw [e, map_mul, valuation_const_eq_one_of_comap_eq_place P h₂ (div_ne_zero hw₁0 hw₂0), one_mul]
    exact hz₂
  have heq : P₁.1 = Q' := le_antisymm
    (valuationSubring_le_of_root_sub_const_lt_one P ht0 htu htmax hdisc hl hζ hw₁0 hu1 (huw w₁ hw₁) hz hzgen P₁.1 Q' h₁ hQ' hz₁
      hzQ')
    (valuationSubring_le_of_root_sub_const_lt_one P ht0 htu htmax hdisc hl hζ hw₁0 hu1 (huw w₁ hw₁) hz hzgen Q' P₁.1 hQ' h₁ hzQ'
      hz₁)
  intro x
  rw [heq]
  rfl

end G
end PadicSections
