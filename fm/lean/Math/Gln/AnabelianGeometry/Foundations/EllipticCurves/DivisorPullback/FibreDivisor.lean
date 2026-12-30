import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.ValueZeroIffPole
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_B
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem co_eq {P : PtL a L} {x y x' y' : L} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, e⟩ := h'
  simp only [Point.some.injEq] at e
  exact e

variable (hF : IsFunField K L)
include hF

theorem coord_not_mem_range_of_nonconstant (ha : IsLegendreParameter a) {w : PtL a L} (hw : IsNonconstantPoint a w) {x y : L} (h : HasAffineCoordinates₂ w x y) :
    x ∉ Set.range (algebraMap K L) := by
  rintro ⟨x', rfl⟩
  obtain ⟨h0, rfl⟩ := h
  have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h0
  have halg : IsAlgebraic K y := by
    refine ⟨X ^ 2 - C (x' * (x' - 1) * (x' - a)), ?_, ?_⟩
    · exact X_pow_sub_C_ne_zero (by norm_num) _
    · simp [hxy]
  obtain ⟨y', rfl⟩ := hF.2.2 y halg
  have eK : y' ^ 2 = x' * (x' - 1) * (x' - a) := by
    apply (algebraMap K L).injective
    rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_one]; exact hxy
  apply hw
  refine ⟨.some x' y' (LtL_E2_E.legendre_nonsingular_of_equation₃ ha eK), ?_⟩
  obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) (a := a) rfl (LtL_E2_E.legendre_nonsingular_of_equation₃ ha eK)
  unfold ct; rw [e3]

omit hF in
theorem nonconstant_sub_ct {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) : IsNonconstantPoint a (u - ct a P : PtL a L) := by
  rintro ⟨R, hR⟩
  apply hu
  refine ⟨R + P, ?_⟩
  rw [ct_add₂, hR, sub_add_cancel]

omit hF in
theorem ne_zero_of_nonconstant {w : PtL a L} (hw : IsNonconstantPoint a w) : w ≠ 0 := by
  rintro rfl; exact hw ⟨0, ct_zero₂⟩

theorem coord_ne_zero_of_nonconstant (ha : IsLegendreParameter a) {w : PtL a L} (hw : IsNonconstantPoint a w) {x y : L} (h : HasAffineCoordinates₂ w x y) : x ≠ 0 ∧ y ≠ 0 ∧ x / y ≠ 0 := by
  have hx := coord_not_mem_range_of_nonconstant a hF ha hw h
  have hx0 : x ≠ 0 := fun h0 => hx ⟨0, by rw [h0, map_zero]⟩
  obtain ⟨h0, -⟩ := h
  have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h0
  have hy0 : y ≠ 0 := by
    rintro rfl
    have e : x * (x - 1) * (x - algebraMap K L a) = 0 := by rw [← hxy]; ring
    rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact hx0 e
      · exact hx ⟨1, by rw [map_one]; linear_combination -e⟩
    · exact hx ⟨a, by linear_combination -e⟩
  exact ⟨hx0, hy0, div_ne_zero hx0 hy0⟩

omit hF in
theorem co_ex {w : PtL a L} (hw : w ≠ 0) : ∃ x y, HasAffineCoordinates₂ w x y := by
  rcases w with _ | ⟨x, y, h⟩
  · exact absurd rfl hw
  · exact ⟨x, y, h, rfl⟩

variable [IsAlgClosed K]

theorem exists_isPointPullback (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) : ∃ E, IsPointPullback a u P E := by
  obtain ⟨x, y, hco⟩ := co_ex a (ne_zero_of_nonconstant a (nonconstant_sub_ct a hu P))
  obtain ⟨-, -, hq0⟩ := coord_ne_zero_of_nonconstant a hF ha (nonconstant_sub_ct a hu P) hco
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base K L hF).2.2.1 (x / y) hq0
  refine ⟨D.filter (fun Q => vp a u Q = P), fun Q => ⟨fun hne => Finsupp.filter_apply_neg _ _ hne, fun heq x' y' t hco' ht => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := co_eq a hco hco'
  have e : (D.filter (fun Q => vp a u Q = P)) Q = D Q := Finsupp.filter_apply_pos _ _ heq
  rw [e]; exact hD Q t ht

theorem pb_unique (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) {E E' : HDiv K L} (h : IsPointPullback a u P E) (h' : IsPointPullback a u P E') :
    E = E' := by
  ext Q
  by_cases hq : vp a u Q = P
  · obtain ⟨x, y, hco⟩ := co_ex a (ne_zero_of_nonconstant a (nonconstant_sub_ct a hu P))
    obtain ⟨t, ht⟩ := exU hF Q
    have e1 := (h Q).2 hq x y t hco ht
    have e2 := (h' Q).2 hq x y t hco ht
    rw [e1] at e2
    exact le_antisymm ((ValuationOrderLemmas.zpow_le_iff ht _ _).1 e2.ge) ((ValuationOrderLemmas.zpow_le_iff ht _ _).1 e2.le)
  · rw [(h Q).1 hq, (h' Q).1 hq]

omit hF in
def FibreDivisor₂ (u : PtL a L) (P : Pt a) : HDiv K L := epsilon (IsPointPullback a u P)

theorem isPointPullback_fibreDivisor (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) : IsPointPullback a u P (FibreDivisor₂ a u P) :=
  epsilon_spec (exists_isPointPullback a hF ha hu P)

theorem eq_fibreDivisor_of_isPointPullback (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) {E : HDiv K L} (h : IsPointPullback a u P E) : E = FibreDivisor₂ a u P :=
  pb_unique a hF ha hu P h (isPointPullback_fibreDivisor a hF ha hu P)

theorem EP_eq_zero_of_vp_ne (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) {P : Pt a} {Q : HPlace K L} (hq : vp a u Q ≠ P) : FibreDivisor₂ a u P Q = 0 :=
  ((isPointPullback_fibreDivisor a hF ha hu P) Q).1 hq

theorem EP_eq_ord_of_vp_eq (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) {P : Pt a} {Q : HPlace K L} (hq : vp a u Q = P) {x y : L}
    (hco : HasAffineCoordinates₂ (u - ct a P) x y) : FibreDivisor₂ a u P Q = ord Q (x / y) := by
  obtain ⟨-, -, hq0⟩ := coord_ne_zero_of_nonconstant a hF ha (nonconstant_sub_ct a hu P) hco
  obtain ⟨t, ht⟩ := exU hF Q
  exact (ord_eq_of hF Q hq0 ht (((isPointPullback_fibreDivisor a hF ha hu P) Q).2 hq x y t hco ht)).symm

theorem sub_pole (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) {P : Pt a} {Q : HPlace K L} (hq : vp a u Q = P) {x y : L}
    (hco : HasAffineCoordinates₂ (u - ct a P) x y) : x ∉ Q.1 := by
  obtain ⟨h0, e0⟩ := hco
  have hv : vp a (u - ct a P) Q = 0 := by rw [pointValue_sub a hF hE1 ha, pointValue_constPoint, hq, sub_self]
  rw [e0] at hv
  exact (pointValue_eq_zero_iff_pole hF ha h0 Q).1 hv

theorem fibreDivisor_pos_of_pointValue_eq (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) {P : Pt a} {Q : HPlace K L} (hq : vp a u Q = P) :
    0 < FibreDivisor₂ a u P Q := by
  obtain ⟨x, y, hco⟩ := co_ex a (ne_zero_of_nonconstant a (nonconstant_sub_ct a hu P))
  rw [EP_eq_ord_of_vp_eq a hF ha hu hq hco]
  have hx := sub_pole a hF hE1 ha hu hq hco
  exact (pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ hco.1) hx).2.2.1

theorem EP_nonneg (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (P : Pt a) (Q : HPlace K L) : 0 ≤ FibreDivisor₂ a u P Q := by
  by_cases hq : vp a u Q = P
  · exact (fibreDivisor_pos_of_pointValue_eq a hF hE1 ha hu hq).le
  · rw [EP_eq_zero_of_vp_ne a hF ha hu hq]

end LtL_E3_B
end PadicSections.G.LocalCurveModels
