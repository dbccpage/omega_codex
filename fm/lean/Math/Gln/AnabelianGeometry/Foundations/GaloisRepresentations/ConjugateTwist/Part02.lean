import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.Part04
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ConjugateTwist.Part01

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

theorem cm_mul₂ {K : Type} [Field K] {a b : TripodPairGroup K 2} (ha : CentralizesProjectionKernel a) (hb : CentralizesProjectionKernel b) : CentralizesProjectionKernel (a * b) := by
  intro f hf
  rw [mul_assoc, hb f hf, ← mul_assoc, ha f hf, mul_assoc]

theorem cm_inv₂ {K : Type} [Field K] {a : TripodPairGroup K 2} (ha : CentralizesProjectionKernel a) : CentralizesProjectionKernel a⁻¹ := by
  intro f hf
  have e := ha f hf
  calc a⁻¹ * f = a⁻¹ * f * a * a⁻¹ := by group
    _ = a⁻¹ * (a * f) * a⁻¹ := by rw [mul_assoc a⁻¹ f a, ← e]
    _ = f * a⁻¹ := by group

theorem lift_eq_of_conj_section_eq {K : Type} [Field K] [NumberField K] (S : Set (ValuationSubring K)) (hS : S.Finite)
    (hOL : ContainsPlacesOverPrime 2 S) (W : Subgroup (HE.GK K)) (hW : IsOpen (W : Set (HE.GK K)))
    (s : W →* TripodPairGroup K 2) (hπ : ∀ g, Tpi K 2 (s g) = g)
    (hT : ∀ f ∈ (Tpi K 2).ker, CentralizesProjectionKernel f ∨ f ^ 2 = 1 → f = 1)
    (ι : HE.GK K) (hN : ∀ g : W, ι * g.1 * ι⁻¹ ∈ W) (q : W) (hq : q.1 = ι * ι)
    (c h : TripodPairGroup K 2) (hc : Tpi K 2 c = ι) (hcm : CentralizesProjectionKernel c) (hh : Tpi K 2 h = ι)
    (hconj : ∀ g g' : W, g'.1 = ι * g.1 * ι⁻¹ → s g' = h * s g * h⁻¹)
    (hs2 : CentralizesProjectionKernel (s q)) : h = c := by
  have hz : h * h = s q := by
    have key := eq_one_of_mem_ker_of_commute_section K S hS hOL W hW s hπ ((s q)⁻¹ * (h * h)) ?_ ?_
    · exact (inv_mul_eq_one.mp key).symm
    · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hπ, hh, hq, inv_mul_cancel]
    · intro g
      obtain ⟨g1, hg1⟩ : ∃ g1 : W, g1.1 = ι * g.1 * ι⁻¹ := ⟨⟨_, hN g⟩, rfl⟩
      obtain ⟨g2, hg2⟩ : ∃ g2 : W, g2.1 = ι * g1.1 * ι⁻¹ := ⟨⟨_, hN g1⟩, rfl⟩
      have e1 : s g1 = h * s g * h⁻¹ := hconj g g1 hg1
      have e2 : s g2 = h * s g1 * h⁻¹ := hconj g1 g2 hg2
      have e3 : g2 = q * g * q⁻¹ := Subtype.ext (by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hg2, hg1, hq]; group)
      have e4 : s g2 = s q * s g * (s q)⁻¹ := by rw [e3, map_mul, map_mul, map_inv]
      rw [e1] at e2
      have e5 : s q * s g * (s q)⁻¹ = (h * h) * s g * (h * h)⁻¹ := by rw [← e4, e2]; group
      calc (s q)⁻¹ * (h * h) * s g = (s q)⁻¹ * ((h * h) * s g * (h * h)⁻¹) * (h * h) := by group
        _ = (s q)⁻¹ * (s q * s g * (s q)⁻¹) * (h * h) := by rw [e5]
        _ = s g * ((s q)⁻¹ * (h * h)) := by group
  obtain ⟨f, hf⟩ : ∃ f, f = c⁻¹ * h := ⟨_, rfl⟩
  have hfk : f ∈ (Tpi K 2).ker := by rw [MonoidHom.mem_ker, hf, map_mul, map_inv, hc, hh, inv_mul_cancel]
  have hhf : h = c * f := by rw [hf, mul_inv_cancel_left]
  have hcf := hcm f hfk
  have hff : f * f = (c * c)⁻¹ * s q := by
    have e : c * c * (f * f) = s q := by
      rw [← hz, hhf]
      calc c * c * (f * f) = c * (c * f) * f := by group
        _ = c * (f * c) * f := by rw [hcf]
        _ = c * f * (c * f) := by group
    rw [← e]; group
  have hy : f ^ 2 = 1 := by
    rw [pow_two, hff]
    apply hT
    · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hc, hπ, hq, inv_mul_cancel]
    · left; exact cm_mul₂ (cm_inv₂ (cm_mul₂ hcm hcm)) hs2
  have hf1 : f = 1 := hT f hfk (Or.inr hy)
  rw [hhf, hf1, mul_one]

end ModTwoSections
end G
end PadicSections
