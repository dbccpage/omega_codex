import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.LiftAtPlace

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem mem_place_of_hasValueAt (P : HPlace k K₁) {c : K₁} {a : k} (h : VValAt P c a) : c ∈ P.1 := by
  have : c = (c - algebraMap k K₁ a) + algebraMap k K₁ a := by ring
  rw [this]
  exact P.1.add_mem _ _ ((P.1.valuation_le_one_iff _).1 h.le) (P.2.1 a)

theorem valuation_eq_one_of_value_ne_zero₄ (P : HPlace k K₁) (hres : VEvValEx P) (g : K₁) (hg : g ∈ P.1)
    (h : vEvVal P hres ⟨g, hg⟩ ≠ 0) : P.1.valuation g = 1 := by
  refine le_antisymm ((P.1.valuation_le_one_iff _).2 hg) (not_lt.1 fun hl => h ?_)
  exact vEvVal_eq P hres ⟨g, hg⟩ (by simpa using hl)

theorem valuation_lt_one_of_value_eq_zero (P : HPlace k K₁) (hres : VEvValEx P) (g : K₁) (hg : g ∈ P.1)
    (h : vEvVal P hres ⟨g, hg⟩ = 0) : P.1.valuation g < 1 := by
  have := vEvVal_spec P hres ⟨g, hg⟩
  rw [h, map_zero, sub_zero] at this
  exact this

theorem eq_zero_of_valuation_lt_one_off_finite₂ (hunif : ∀ P : HPlace k K₁, ∃ t : K₁, IsUnif P t)
    (hdiv : ∀ f : K₁, f ≠ 0 → ∃ D : HDiv k K₁, IsDivOf k K₁ f D) [Infinite (HPlace k K₁)]
    (H : K₁) (E : Set (HPlace k K₁)) (hE : E.Finite) (h : ∀ P, P ∉ E → P.1.valuation H < 1) :
    H = 0 := by
  by_contra hH
  have hf := (PadicSections.V.finite_places_valuation_ne_one hunif hdiv hH).union hE
  obtain ⟨P, hP⟩ := hf.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have := h P hP.2
  rw [hP.1] at this
  exact lt_irrefl _ this

theorem jets_valuation_at_good_place {x : F} {m L : ℕ} (ph : Fin m → F) (ℓ : ∀ r, VEvLift (k := k) x (ph r) L)
    (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P)
    (hresw : VEvValEx w) (hresP : VEvValEx P) (hx : x ∈ w.1) (hph : ∀ r, ph r ∈ w.1)
    (hu : ∀ r, w.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) = 1)
    (hT : ∀ r i, (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ w.1)
    (c0 : k) (hs : IsUnif w (x - algebraMap k F c0)) (c : Fin m → K₁) (a : Fin m → k)
    (hca : ∀ r, VValAt P (c r) (a r)) (e0 : ℕ) (he0 : e0 ≤ L)
    (hord : w.1.valuation (∑ r, algebraMap k F (a r) * ph r) =
      w.1.valuation (x - algebraMap k F c0) ^ e0) :
    (∀ i < e0, P.1.valuation (∑ r, c r * z (((ℓ r).a.coeff i : (ℓ r).R) : F)) < 1) ∧
      P.1.valuation (∑ r, c r * z (((ℓ r).a.coeff e0 : (ℓ r).R) : F)) = 1 := by
  obtain ⟨h1, h2⟩ := lift_coeff_values_at_place ph ℓ w hresw hx hph hu hT c0 hs a e0 he0 hord
  have hcm : ∀ r, c r ∈ P.1 := fun r => mem_place_of_hasValueAt P (hca r)
  have hzT : ∀ r i, z (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ P.1 :=
    fun r i => (mem_placeBelow_iff z P _).1 (hw ▸ hT r i)
  have hmem : ∀ i, ∑ r, c r * z (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ P.1 :=
    fun i => sum_mem fun r _ => P.1.mul_mem _ _ (hcm r) (hzT r i)
  have hv : ∀ i, vEvVal P hresP ⟨_, hmem i⟩ =
      ∑ r, a r * vEvVal w hresw ⟨(((ℓ r).a.coeff i : (ℓ r).R) : F), hT r i⟩ := by
    intro i
    have he : (⟨_, hmem i⟩ : P.1) = ∑ r, (⟨c r, hcm r⟩ : P.1) * ⟨_, hzT r i⟩ := by
      apply Subtype.val_injective
      show _ = P.1.subtype _
      rw [map_sum]; rfl
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, vEvVal_eq P hresP ⟨c r, hcm r⟩ (hca r),
      value_map_eq_value_placeBelow z P w hw hresw hresP _ (hT r i) (hzT r i)]
  exact ⟨fun i hi => valuation_lt_one_of_value_eq_zero P hresP _ (hmem i) (by rw [hv]; exact h1 i hi),
    valuation_eq_one_of_value_ne_zero₄ P hresP _ (hmem e0) (by rw [hv]; exact h2)⟩

end G
end PadicSections

end
