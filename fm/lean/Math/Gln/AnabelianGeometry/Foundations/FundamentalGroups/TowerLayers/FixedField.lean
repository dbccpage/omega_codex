import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.ValuationTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_eq_one_lt_one_iff_of_ringHom {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K)
    (W' : ValuationSubring K') (e : K' →+* K) (he : ∀ x, x ∈ W' ↔ e x ∈ W) (x : K') :
    (W'.valuation x = 1 ↔ W.valuation (e x) = 1) ∧
      (W'.valuation x < 1 ↔ W.valuation (e x) < 1) := by
  have h1 : W'.valuation x = 1 ↔ W.valuation (e x) = 1 := by
    rw [valuation_eq_one_iff_mem_inv_mem, valuation_eq_one_iff_mem_inv_mem, he, he, map_inv₀]
    simp
  refine ⟨h1, ?_⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, W'.valuation_le_one_iff, W.valuation_le_one_iff, he,
    ne_eq, ne_eq, h1]

theorem mem_inertia_comap {F₁ F₂ X Y : Type} [Field F₁] [Field F₂] [Field X] [Field Y] [Algebra F₁ X]
    [Algebra F₂ Y] (τX : X ≃ₐ[F₁] X) (τY : Y ≃ₐ[F₂] Y) (i : X →+* Y)
    (hc : ∀ a, i (τX a) = τY (i a)) (W : ValuationSubring Y) (hY : τY ∈ galoisInertiaSet F₂ Y W) :
    τX ∈ galoisInertiaSet F₁ X (W.comap i) := by
  obtain ⟨h1, h2⟩ := hY
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · show i (τX a) ∈ W ↔ i a ∈ W
    rw [hc]
    exact h1 _
  · refine (valuation_eq_one_lt_one_iff_of_ringHom W (W.comap i) i (fun x => Iff.rfl) _).2.2 ?_
    rw [map_sub, hc]
    exact h2 _ ha

theorem comap_valuationSubring_ne_top {L Y : Type} [Field L] [Field Y] [Algebra L Y] [Algebra.IsAlgebraic L Y]
    (W : ValuationSubring Y) (hW : W ≠ ⊤) : W.comap (algebraMap L Y) ≠ ⊤ := by
  intro h
  apply hW
  have hL : ∀ c : L, algebraMap L Y c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap L Y) := by rw [h]; trivial
    exact this
  rw [eq_top_iff]
  intro y _
  let φ : L →+* W := (algebraMap L Y).codRestrict W.toSubring hL
  have hφ : (algebraMap W Y).comp φ = algebraMap L Y := by ext; rfl
  have hint : IsIntegral W y := by
    obtain ⟨p, hp, hpy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := L) y).isIntegral
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hpy
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hz]
  exact z.2

def algEquivFixedIntermediateField {L A : Type} [Field L] [Field A] [Algebra L A] (ρ : A ≃ₐ[L] A) :
    IntermediateField L A where
  carrier := {x | ρ x = x}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb]
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  algebraMap_mem' := fun c => by
    simp only [Set.mem_ofPred_eq]
    exact ρ.commutes c
  inv_mem' := fun a ha => by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv₀, ha]

theorem algEquivFixedIntermediateField_mem {L A : Type} [Field L] [Field A] [Algebra L A] (ρ : A ≃ₐ[L] A) (x : A) :
    x ∈ algEquivFixedIntermediateField ρ ↔ ρ x = x := Iff.rfl

end G
end PadicSections

end
