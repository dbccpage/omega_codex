import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section Gen
variable {K : Type} [Field K]

theorem valuation_lt_one_iff_mem_and_inv_notMem₁₃ (O : ValuationSubring K) (g : K) :
    O.valuation g < 1 ↔ g ∈ O ∧ (g ≠ 0 → g⁻¹ ∉ O) := by
  constructor
  · intro h
    refine ⟨(O.valuation_le_one_iff g).1 h.le, fun hg hi => ?_⟩
    have h1 : O.valuation g⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 hi
    have h2 : O.valuation g * O.valuation g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have h3 : O.valuation g * O.valuation g⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
    rw [h2] at h3; exact lt_irrefl _ h3
  · rintro ⟨hm, hi⟩
    have hle : O.valuation g ≤ 1 := (O.valuation_le_one_iff g).2 hm
    refine lt_of_le_of_ne hle fun h1 => ?_
    have hg : g ≠ 0 := by rintro rfl; simp at h1
    apply hi hg
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]

end Gen

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem mem_placeBelow_iff (z : F →ₐ[k] K₁) (P : HPlace k K₁) (g : F) : g ∈ VBs z P ↔ z g ∈ P.1 :=
  Iff.rfl

def placeBelowAlong (z : F →ₐ[k] K₁) (P : HPlace k K₁) (h : VBs z P ≠ ⊤) : HPlace k F :=
  ⟨VBs z P, fun c => by rw [mem_placeBelow_iff, AlgHom.commutes]; exact P.2.1 c, h⟩

theorem placeBelowAlong_val (z : F →ₐ[k] K₁) (P : HPlace k K₁) (h : VBs z P ≠ ⊤) :
    (placeBelowAlong z P h).1 = VBs z P := rfl

theorem valuation_le_one_iff_placeBelow (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P) (g : F) :
    w.1.valuation g ≤ 1 ↔ P.1.valuation (z g) ≤ 1 := by
  rw [w.1.valuation_le_one_iff, P.1.valuation_le_one_iff, hw, mem_placeBelow_iff]

theorem valuation_lt_one_iff_placeBelow (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P) (g : F) :
    w.1.valuation g < 1 ↔ P.1.valuation (z g) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₁₃, valuation_lt_one_iff_mem_and_inv_notMem₁₃, hw, mem_placeBelow_iff, mem_placeBelow_iff, map_inv₀]
  have : z g ≠ 0 ↔ g ≠ 0 := (map_ne_zero_iff z z.toRingHom.injective)
  rw [this]

theorem valuation_eq_one_iff_placeBelow (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P) (g : F) :
    w.1.valuation g = 1 ↔ P.1.valuation (z g) = 1 := by
  constructor
  · intro h
    refine le_antisymm ((valuation_le_one_iff_placeBelow z P w hw g).1 h.le) (not_lt.1 fun hl => ?_)
    have := (valuation_lt_one_iff_placeBelow z P w hw g).2 hl
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    refine le_antisymm ((valuation_le_one_iff_placeBelow z P w hw g).2 h.le) (not_lt.1 fun hl => ?_)
    have := (valuation_lt_one_iff_placeBelow z P w hw g).1 hl
    rw [h] at this; exact lt_irrefl _ this

theorem value_map_eq_value_placeBelow (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P)
    (hresw : VEvValEx w) (hresP : VEvValEx P) (g : F) (hg : g ∈ w.1) (hzg : z g ∈ P.1) :
    vEvVal P hresP ⟨z g, hzg⟩ = vEvVal w hresw ⟨g, hg⟩ := by
  refine vEvVal_eq P hresP _ ?_
  have := vEvVal_spec w hresw ⟨g, hg⟩
  rw [valuation_lt_one_iff_placeBelow z P w hw, map_sub, AlgHom.commutes] at this
  exact this

def constantsToValuationRing₃ (P : HPlace k K₁) : k →+* ↥P.1 where
  toFun c := ⟨algebraMap k K₁ c, P.2.1 c⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem constantsToValuationRing₃_apply (P : HPlace k K₁) (c : k) :
    ((constantsToValuationRing₃ P c : P.1) : K₁) = algebraMap k K₁ c := rfl

theorem constantsToValuationRing₃_val (P : HPlace k K₁) (c : k) (hc : c ≠ 0) :
    P.1.valuation ((constantsToValuationRing₃ P c : P.1) : K₁) = 1 := by
  rw [constantsToValuationRing₃_apply]
  refine le_antisymm ((P.1.valuation_le_one_iff _).2 (P.2.1 c)) (not_lt.1 fun hl => hc ?_)
  exact vEvVal_const P hl

theorem val_iota (P : HPlace k K₁) (hresP : VEvValEx P) (c : k) :
    vEvVal P hresP (constantsToValuationRing₃ P c) = c := vEvVal_alg P hresP c

def comapValuationSubalgebra (z : F →ₐ[k] K₁) (O : ValuationSubring K₁) (hO : ∀ c : k, algebraMap k K₁ c ∈ O) :
    Subalgebra k F where
  carrier := {g | z g ∈ O}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at *; exact O.mul_mem _ _ ha hb
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_add] at *; exact O.add_mem _ _ ha hb
  algebraMap_mem' c := by simp only [Set.mem_ofPred_eq, AlgHom.commutes]; exact hO c

def subalgebraToValuationRing (z : F →ₐ[k] K₁) (O : ValuationSubring K₁) (R : Subalgebra k F)
    (hR : ∀ r ∈ R, z r ∈ O) : ↥R →+* ↥O where
  toFun r := ⟨z r, hR r r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem subalgebraToValuationRing_apply (z : F →ₐ[k] K₁) (O : ValuationSubring K₁) (R : Subalgebra k F)
    (hR : ∀ r ∈ R, z r ∈ O) (r : R) : ((subalgebraToValuationRing z O R hR r : O) : K₁) = z r := rfl

theorem subalgebraToValuationRing_comp (z : F →ₐ[k] K₁) (P : HPlace k K₁) (R : Subalgebra k F)
    (hR : ∀ r ∈ R, z r ∈ P.1) : (subalgebraToValuationRing z P.1 R hR).comp (algebraMap k R) = constantsToValuationRing₃ P := by
  ext c
  simp [subalgebraToValuationRing_apply, constantsToValuationRing₃_apply]

theorem map_mem_valuationSubring_of_mem_adjoin (z : F →ₐ[k] K₁) (O : ValuationSubring K₁) (hO : ∀ c : k, algebraMap k K₁ c ∈ O)
    (s : Set F) (hs : ∀ g ∈ s, z g ∈ O) : ∀ r ∈ Algebra.adjoin k s, z r ∈ O := by
  intro r hr
  exact (Algebra.adjoin_le (S := comapValuationSubalgebra z O hO) hs) hr

theorem finite_places_over_along_embedding (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunif : ∀ P : HPlace k K₁, ∃ t : K₁, IsUnif P t)
    (hdiv : ∀ f : K₁, f ≠ 0 → ∃ D : HDiv k K₁, IsDivOf k K₁ f D) (z : F →ₐ[k] K₁)
    (V : HPlace k F) : {P : HPlace k K₁ | VBs z P = V.1}.Finite := by
  obtain ⟨t, ht⟩ := hunifF V
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have hzt : z t ≠ 0 := (map_ne_zero_iff z z.toRingHom.injective).2 ht0
  refine (PadicSections.V.finite_places_valuation_ne_one hunif hdiv hzt).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP ⊢
  have := (valuation_lt_one_iff_placeBelow z P V hP.symm t).1 ht.1
  exact ne_of_lt this

end G
end PadicSections

end
