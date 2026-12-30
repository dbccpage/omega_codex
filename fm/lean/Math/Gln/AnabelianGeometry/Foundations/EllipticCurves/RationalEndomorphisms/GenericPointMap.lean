import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.RationalPointAddition
noncomputable section
open Classical
namespace PadicSections.G.LtL_T0_C
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_B
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : K}

def GenericPointMap {u0 : PtL a L} (hb : Function.Bijective (vp a u0)) (w : PtL a L) (P : Pt a) : Pt a :=
  vp a w ((Equiv.ofBijective _ hb).symm P)

theorem vp_ofBijective_symm_apply {u0 : PtL a L} (hb : Function.Bijective (vp a u0)) (P : Pt a) :
    vp a u0 ((Equiv.ofBijective _ hb).symm P) = P :=
  Equiv.ofBijective_apply_symm_apply _ hb P

theorem dw_vp_eq_vp {u0 : PtL a L} (hb : Function.Bijective (vp a u0)) (w : PtL a L) (Q : HPlace K L) :
    GenericPointMap hb w (vp a u0 Q) = vp a w Q := by
  simp only [GenericPointMap, Equiv.ofBijective_symm_apply_apply]

theorem dw_zero_apply {u0 : PtL a L} (hb : Function.Bijective (vp a u0)) (P : Pt a) : GenericPointMap hb 0 P = 0 := valueAtPlace_zero₂ a _

theorem coords_valueAtPlace_of_values (ha : IsLegendreParameter a) (Q : HPlace K L) {w : PtL a L} {X Y : L} {X0 Y0 : K} (hw : HasAffineCoordinates₂ w X Y)
    (hX : Val Q X X0) (hY : Val Q Y Y0) : HasAffineCoordinates₂ (vp a w Q) X0 Y0 := by
  have heq := eqn_of_co hw
  have hone : Val Q (1 : L) (1 : K) := by simpa using val_const Q (1 : K)
  have h1 := val_sub Q (val_pow Q hY 2) (val_mul Q (val_mul Q hX (val_sub Q hX hone)) (val_sub Q hX (val_const Q a)))
  rw [heq, sub_self] at h1
  have h2 := val_zero_c Q h1
  have hns : (LegendreAffineCurve a).Nonsingular X0 Y0 := legendre_nonsingular_of_equation ha (by linear_combination h2)
  rw [vp_eq_of_val_coords Q hw hX hY ⟨hns, rfl⟩]
  exact ⟨hns, rfl⟩

theorem exists_addMonoidHom_dw_eq_add (hE2 : E2) [IsAlgClosed K] (hL : IsFunField K L) (ha : IsLegendreParameter a) {u0 : PtL a L}
    (hPl : IsPicardPullbackMap a u0 (pl a u0)) (hPb : ∀ Q, IsPointPullback a u0 (vp a u0 Q) (Finsupp.single Q 1))
    (hb : Function.Bijective (vp a u0)) (w : PtL a L) :
    ∃ A : Pt a →+ Pt a, ∀ P, GenericPointMap hb w P = A P + GenericPointMap hb w 0 := by
  refine ⟨(pu a w).comp (pl a u0), fun P => ?_⟩
  have hpb : ∀ P, IsPointPullback a u0 P (Finsupp.single ((Equiv.ofBijective _ hb).symm P) 1) := by
    intro P; have := hPb ((Equiv.ofBijective _ hb).symm P); rwa [vp_ofBijective_symm_apply] at this
  have h1 := hPl P _ _ (hpb P) (hpb 0)
  rw [AddMonoidHom.comp_apply, h1, QuotientAddGroup.mk_sub, map_sub, (hE2 K L a hL ha w).1,
    (hE2 K L a hL ha w).1]
  simp only [GenericPointMap]; abel

theorem x_coord_ne_algebraMap [IsAlgClosed K] (ha : IsLegendreParameter a) (hL : IsFunField K L) {u0 : PtL a L} (hNc : IsNonconstantPoint a u0) {x y : L}
    (hu : HasAffineCoordinates₂ u0 x y) (c : K) : x ≠ algebraMap K L c := by
  intro hc
  have heq := eqn_of_co hu
  rw [hc] at heq
  have halg : IsAlgebraic K y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (c * (c - 1) * (c - a)), Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_one]
    rw [heq]; ring
  obtain ⟨d, hd⟩ := hL.2.2 y halg
  have hns : (LegendreAffineCurve a).Nonsingular c d := by
    refine legendre_nonsingular_of_equation ha ?_
    apply (algebraMap K L).injective
    simp only [map_pow, map_mul, map_sub, map_one, hd]
    rw [heq]
  apply hNc
  have hu' : HasAffineCoordinates₂ u0 (algebraMap K L c) (algebraMap K L d) := by rw [← hc, hd]; exact hu
  exact ⟨Point.some c d hns, co_uniq (coords_constantPoint ⟨hns, rfl⟩) hu'⟩


theorem re_one (S : Subfield K) : IsRationalEndomorphism a S 1 := by
  right
  refine ⟨![MvPolynomial.X 0, MvPolynomial.X 1, 1], ?_, ?_⟩
  · intro i d; fin_cases i
    · exact cs_X 0 d
    · exact cs_X 1 d
    · exact cs_one d
  · refine Filter.Eventually.of_forall fun P x y h => ⟨by simp, ?_⟩
    simpa using h

theorem re_of [IsAlgClosed K] (ha : IsLegendreParameter a) (hL : IsFunField K L) {S : Subfield K} {u0 : PtL a L} {x y : L}
    (hu : HasAffineCoordinates₂ u0 x y) (hb : Function.Bijective (vp a u0)) {w : PtL a L} (hw : HasCoordsIn₂ (RationalValueSubfield S ![x, y] : Set L) w)
    (δ : AddMonoid.End (Pt a)) (hδ : ∀ P, δ P = GenericPointMap hb w P) : IsRationalEndomorphism a S δ := by
  rcases co_cases w with h0 | ⟨X, Y, hXY⟩
  · left; refine DFunLike.ext _ _ fun P => ?_
    rw [hδ, h0, dw_zero_apply]; rfl
  right
  obtain ⟨hX, hY⟩ := hw X Y hXY
  obtain ⟨p, q, hp, hq, hq0, hXe⟩ := hX
  obtain ⟨p', q', hp', hq', hq0', hYe⟩ := hY
  refine ⟨![p * q', p' * q, q * q'], ?_, ?_⟩
  · intro i d; fin_cases i
    · exact cs_mul hp hq' d
    · exact cs_mul hp' hq d
    · exact cs_mul hq hq' d
  have hg0 : MvPolynomial.aeval ![x, y] (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq0 hq0'
  have hfin := ZeroSetFiniteness.finite_valuation_ne_one₂ hL hg0
  rw [Filter.eventually_cofinite]
  refine (hfin.preimage (Equiv.ofBijective _ hb).symm.injective.injOn).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hP ⊢
  intro hv
  apply hP
  intro x0 y0 hP0
  have hQ : vp a u0 ((Equiv.ofBijective _ hb).symm P) = P := vp_ofBijective_symm_apply hb P
  have hP00 : P ≠ 0 := by rintro rfl; obtain ⟨h, hc⟩ := hP0; exact Point.some_ne_zero h hc.symm
  obtain ⟨x1, y1, hx1, hy1, hc1⟩ := exists_coords_valueAtPlace_of_ne_zero ((Equiv.ofBijective _ hb).symm P) hu (by rw [hQ]; exact hP00)
  rw [hQ] at hc1
  obtain ⟨e1, e2⟩ := co_eq hc1 hP0
  subst e1 e2
  have hv2 : ∀ i, Val ((Equiv.ofBijective _ hb).symm P) (![x, y] i) (![x1, y1] i) := by
    intro i; fin_cases i
    · exact hx1
    · exact hy1
  have hgv := val_pol _ _ _ hv2 (q * q')
  have hne : MvPolynomial.eval ![x1, y1] (q * q') ≠ 0 := by
    intro h0; rw [h0] at hgv
    have := (val_def _).1 hgv
    rw [map_zero, sub_zero, hv] at this
    exact lt_irrefl _ this
  rw [map_mul] at hne
  have hq1 : MvPolynomial.eval ![x1, y1] q ≠ 0 := left_ne_zero_of_mul hne
  have hq1' : MvPolynomial.eval ![x1, y1] q' ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨by simpa using mul_ne_zero hq1 hq1', ?_⟩
  have hXv : Val ((Equiv.ofBijective _ hb).symm P) X
      (MvPolynomial.eval ![x1, y1] p / MvPolynomial.eval ![x1, y1] q) := by
    rw [hXe]; exact val_div _ (val_pol _ _ _ hv2 p) (val_pol _ _ _ hv2 q) hq1
  have hYv : Val ((Equiv.ofBijective _ hb).symm P) Y
      (MvPolynomial.eval ![x1, y1] p' / MvPolynomial.eval ![x1, y1] q') := by
    rw [hYe]; exact val_div _ (val_pol _ _ _ hv2 p') (val_pol _ _ _ hv2 q') hq1'
  have hco := coords_valueAtPlace_of_values ha _ hXY hXv hYv
  rw [hδ]
  convert hco using 1
  all_goals try rfl
  all_goals (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, map_mul]; field_simp)

end PadicSections.G.LtL_T0_C
