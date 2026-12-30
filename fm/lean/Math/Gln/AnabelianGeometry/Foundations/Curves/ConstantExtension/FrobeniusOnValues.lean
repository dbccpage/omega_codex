import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F]

omit [IsAlgClosed kb] in
theorem valuation_mul_sub_const_lt_one {V : B.HPlace kb F} {x y : F} {a b : kb}
    (hx : V.1.valuation (x - algebraMap kb F a) < 1) (hy : V.1.valuation (y - algebraMap kb F b) < 1)
    (hyV : y ∈ V.1) : V.1.valuation (x * y - algebraMap kb F (a * b)) < 1 := by
  have e : x * y - algebraMap kb F (a * b) =
      (x - algebraMap kb F a) * y + algebraMap kb F a * (y - algebraMap kb F b) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hx ((V.1.valuation_le_one_iff y).2 hyV)
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hy ((V.1.valuation_le_one_iff _).2 (V.2.1 a))

omit [IsAlgClosed kb] in
theorem valuation_add_sub_const_lt_one {V : B.HPlace kb F} {x y : F} {a b : kb}
    (hx : V.1.valuation (x - algebraMap kb F a) < 1) (hy : V.1.valuation (y - algebraMap kb F b) < 1) :
    V.1.valuation (x + y - algebraMap kb F (a + b)) < 1 := by
  have e : x + y - algebraMap kb F (a + b) = (x - algebraMap kb F a) + (y - algebraMap kb F b) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

def PlaceEvaluationHom {K : Type} [Field K] (ι : K →+* F) (hF : B.IsFunField kb F) (V : B.HPlace kb F) :
    V.1.comap ι →+* kb where
  toFun y := PlaceValue V (ι y)
  map_one' := placeValue_eq (by simp)
  map_mul' x y := placeValue_eq (by
    rw [MulMemClass.coe_mul, map_mul]
    exact valuation_mul_sub_const_lt_one (fontaineMazurCompatibleSystem₂_value hF x.2) (fontaineMazurCompatibleSystem₂_value hF y.2) y.2)
  map_zero' := placeValue_eq (by simp)
  map_add' x y := placeValue_eq (by
    rw [AddMemClass.coe_add, map_add]
    exact valuation_add_sub_const_lt_one (fontaineMazurCompatibleSystem₂_value hF x.2) (fontaineMazurCompatibleSystem₂_value hF y.2))

def ResidueFieldEmbeddingOfPlace {K : Type} [Field K] (ι : K →+* F) (hF : B.IsFunField kb F) (V : B.HPlace kb F) :
    IsLocalRing.ResidueField (V.1.comap ι) →+* kb :=
  haveI : IsLocalHom (PlaceEvaluationHom ι hF V) := ⟨fun a ha => by
    have h0 : PlaceValue V (ι a) ≠ 0 := ha.ne_zero
    rw [ValuationSubring.valuation_eq_one_iff]
    have h2 := valuation_comap_le_iff₃ ι V.1 (a : K) 1
    have h3 := valuation_comap_le_iff₃ ι V.1 (1 : K) (a : K)
    rw [map_one, map_one] at h2 h3
    have hle : V.1.valuation (ι a) ≤ 1 := (V.1.valuation_le_one_iff _).2 a.2
    have hge : 1 ≤ V.1.valuation (ι a) := by
      by_contra hlt
      rw [not_le] at hlt
      exact h0 (placeValue_eq (by simpa using hlt))
    exact le_antisymm (h2.2 hle) (h3.2 hge)⟩
  IsLocalRing.ResidueField.lift (PlaceEvaluationHom ι hF V)

theorem residueFieldEmbeddingOfPlace_res {K : Type} [Field K] (ι : K →+* F) (hF : B.IsFunField kb F)
    (V : B.HPlace kb F) (y : V.1.comap ι) :
    ResidueFieldEmbeddingOfPlace ι hF V (IsLocalRing.residue _ y) = PlaceValue V (ι y) := rfl

theorem residueFieldEmbeddingOfPlace_resid {K : Type} [Field K] (ι : K →+* F) (hF : B.IsFunField kb F)
    (V : B.HPlace kb F) (b : K) (hb : ι b ∈ V.1) :
    ResidueFieldEmbeddingOfPlace ι hF V (resid (V.1.comap ι) b) = PlaceValue V (ι b) := by
  have hb' : b ∈ V.1.comap ι := hb
  unfold resid
  rw [dif_pos hb']
  rfl


section push
variable {K : Type} [Field K] (ι : K →+* F) (s : B.ConstantPreservingAut₃ kb F) (Q : ℕ)
  (hs1 : ∀ x : K, s.σ (ι x) = ι x) (hs2 : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q)

omit [IsAlgClosed kb] in
include hs1 in
theorem push_comap_eq_comap (V : B.HPlace kb F) :
    (B.HPlace.push s V).1.comap ι = V.1.comap ι := by
  ext x
  change s.σ.symm (ι x) ∈ V.1 ↔ ι x ∈ V.1
  rw [show s.σ.symm (ι x) = ι x from (RingEquiv.symm_apply_eq _).2 (hs1 x).symm]

include hs1 hs2 in
theorem placeValue_push_eq_pow (hF : B.IsFunField kb F) (V : B.HPlace kb F) (y : K) (hy : ι y ∈ V.1) :
    PlaceValue (B.HPlace.push s V) (ι y) = PlaceValue V (ι y) ^ Q := by
  apply placeValue_eq
  have hc := fontaineMazurCompatibleSystem₂_value hF hy
  have e : s.σ.symm (ι y - algebraMap kb F (PlaceValue V (ι y) ^ Q)) = ι y - algebraMap kb F (PlaceValue V (ι y)) := by
    rw [map_sub, (RingEquiv.symm_apply_eq _).2 (hs1 y).symm]
    congr 1
    rw [RingEquiv.symm_apply_eq, hs2, map_pow]
  have := valuation_comap_lt_iff₂ (s.σ.symm : F →+* F) V.1 (ι y - algebraMap kb F (PlaceValue V (ι y) ^ Q)) 1
  rw [map_one, map_one, map_one] at this
  change (V.1.comap (s.σ.symm : F →+* F)).valuation _ < 1
  rw [this]
  change V.1.valuation (s.σ.symm _) < 1
  rw [e]; exact hc

include hs1 hs2 in
theorem iterate_push_comap_and_placeValue (hF : B.IsFunField kb F) (V : B.HPlace kb F) (m : ℕ) :
    ((B.HPlace.push s)^[m] V).1.comap ι = V.1.comap ι ∧
      ∀ y : K, ι y ∈ V.1 → PlaceValue ((B.HPlace.push s)^[m] V) (ι y) = PlaceValue V (ι y) ^ (Q ^ m) := by
  induction m with
  | zero => exact ⟨rfl, fun y _ => by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(push_comap_eq_comap ι s hs1 _).trans ih.1, fun y hy => ?_⟩
    have hyW : ι y ∈ ((B.HPlace.push s)^[m] V).1 := by
      have : y ∈ ((B.HPlace.push s)^[m] V).1.comap ι := by rw [ih.1]; exact hy
      exact this
    rw [placeValue_push_eq_pow ι s Q hs1 hs2 hF _ y hyW, ih.2 y hy, ← pow_mul, pow_succ]

end push

end ConstantBaseChange
end G
end PadicSections
