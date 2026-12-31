import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LineLeadingTerm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentFactorization
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_mul_sub_one_le_of_near_one {K : Type} [NormedCommRing K] [IsUltrametricDist K] {ρ : ℝ} (hρ : ρ ≤ 1) (h1 : ‖(1 : K)‖ ≤ 1)
    {a b : K} (ha : ‖a - 1‖ ≤ ρ) (hb : ‖b - 1‖ ≤ ρ) : ‖a * b - 1‖ ≤ ρ := by
  have hbn : ‖b‖ ≤ 1 := by
    have : b = 1 + (b - 1) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₁₁ h1 (hb.trans hρ)
  have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [this, mul_comm]
  exact ultrametric_norm_add_le_of_le₁₁ (norm_mul_le_of_le_one_of_le₄ hbn ha) hb

theorem norm_le_one_of_norm_sub_one_le₂ {K : Type} [NormedCommRing K] [IsUltrametricDist K] {ρ : ℝ} (hρ : ρ ≤ 1) (h1 : ‖(1 : K)‖ ≤ 1)
    {a : K} (ha : ‖a - 1‖ ≤ ρ) : ‖a‖ ≤ 1 := by
  have : a = 1 + (a - 1) := by ring
  rw [this]; exact ultrametric_norm_add_le_of_le₁₁ h1 (ha.trans hρ)

theorem chordProductSplitting_holds : ChordProductSplitting := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W
  haveI := S.C.um.1
  haveI := W.C.um.1
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  set Ph := RationalSeriesSubring S
  have hPh := isClosed_rationalSeriesSubring S
  set LT := SubringBoundedLaurentRing W.C Ph hPh
  have ULT := isCompleteUltrametricRing_subring_series W.C Ph hPh
  haveI : IsUltrametricDist (CoeffSubringSeries W.C Ph hPh) := ULT.1
  have h1W : ‖(1 : CoeffSubringSeries W.C Ph hPh)‖ ≤ 1 := ULT.2.2
  set z1 := W.ψ T.x - W.C.c (ChordSumX T)
  have hz1W : z1 ∈ CoeffSubringSeries W.C Ph hPh :=
    Subring.sub_mem _ (psi_x_mem_rationalDoubleSeriesSubring T W) (const_mem_rationalDoubleSeriesSubring W (chordSumX_mem_rationalSeriesSubring T))
  obtain ⟨hd1, hn1, hl1⟩ := psi_x_sub_const_leading_coeff_bounds T W (ChordSumX T) (chordSumX_mem_rationalSeriesSubring T) (norm_chordSumX_le_one T) (exists_inv_chordSumX_sub_const_coeff T)
  obtain ⟨β1, β1i, w1, he1, hp1, hpi1, hb1, hb1n, hbi1n, hw1⟩ := exists_monomial_unit_factorization LT ULT ⟨z1, hz1W⟩
    (fun j => -(2 * (T.e j : ℤ))) ρ hρ0 hρ1
    (fun j => by
      obtain ⟨v, hvP, hv, hvn⟩ := hd1 j
      exact ⟨⟨v, hvP⟩, Subtype.ext hv, hvn⟩) hn1 hl1
  set z2 := W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2
  have hz2W : z2 ∈ CoeffSubringSeries W.C Ph hPh :=
    Subring.sub_mem _ (Subring.sub_mem _ (psi_y_mem_rationalDoubleSeriesSubring T W) (Subring.mul_mem _ (const_mem_rationalDoubleSeriesSubring W (slope_mem_rationalSeriesSubring T))
      (Subring.sub_mem _ (psi_x_mem_rationalDoubleSeriesSubring T W) (const_mem_rationalDoubleSeriesSubring W (point_mem_rationalSeriesSubring T 2).1)))) (const_mem_rationalDoubleSeriesSubring W (point_mem_rationalSeriesSubring T 2).2)
  obtain ⟨hd2, hn2, hl2⟩ := chord_line_leading_coeff_bounds T W
  obtain ⟨β2, β2i, w2, he2, hp2, hpi2, hb2, hb2n, hbi2n, hw2⟩ := exists_monomial_unit_factorization LT ULT ⟨z2, hz2W⟩
    (fun j => -(3 * (T.e j : ℤ))) ρ hρ0 hρ1
    (fun j => by
      obtain ⟨v, hvP, hv, hvn⟩ := hd2 j
      exact ⟨⟨v, hvP⟩, Subtype.ext hv, hvn⟩) hn2 hl2
  obtain ⟨y1, hy1, hy1n⟩ := exists_inv_one_add_norm_le_one ULT (w1 - 1) (lt_of_le_of_lt hw1 hρ1)
  obtain ⟨y2, hy2, hy2n⟩ := exists_inv_one_add_norm_le_one ULT (w2 - 1) (lt_of_le_of_lt hw2 hρ1)
  rw [add_sub_cancel] at hy1 hy2
  have hy2r : ‖y2 - 1‖ ≤ ρ := by
    have : y2 - 1 = -((w2 - 1) * y2) := by linear_combination hy2
    rw [this, norm_neg, mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hy2n hw2
  set li : CoeffSubringSeries W.C Ph hPh := DiscMonomial₃ LT (-(fun j => -(3 * (T.e j : ℤ)))) * β2i * y2
  have hli : z2 * li.1 = 1 := by
    have : (⟨z2, hz2W⟩ : CoeffSubringSeries W.C Ph hPh) * li = 1 := by
      rw [he2]
      have hm := discMonomial_mul_neg LT (fun j => -(3 * (T.e j : ℤ)))
      linear_combination (β2 * β2i * (w2 * y2)) * hm + (w2 * y2) * hb2 + hy2
    exact congrArg Subtype.val this
  set zi : CoeffSubringSeries W.C Ph hPh := DiscMonomial₃ LT (-(fun j => -(2 * (T.e j : ℤ)))) * β1i * y1
  have hzi : z1 * zi.1 = 1 := by
    have : (⟨z1, hz1W⟩ : CoeffSubringSeries W.C Ph hPh) * zi = 1 := by
      rw [he1]
      have hm := discMonomial_mul_neg LT (fun j => -(2 * (T.e j : ℤ)))
      linear_combination (β1 * β1i * (w1 * y1)) * hm + (w1 * y1) * hb1 + hy1
    exact congrArg Subtype.val this
  have hzin : ‖zi‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_discMonomial_le_one₂ LT _) hbi1n) hy1n
  obtain ⟨v, hv, hvn⟩ := exists_inverse_add_yc_norm_le_one T
  have hvP : v ∈ Ph := inv_mem_rationalSeriesSubring (Subring.add_mem _ (point_mem_rationalSeriesSubring T 0).2 (chordSumY_mem_rationalSeriesSubring T))
    (ultrametric_norm_add_le_of_le₁₁ (T.on 0).2.1.1 (by
      have : ChordSumY T = (T.p 0).2 + (ChordSumY T - (T.p 0).2) := by ring
      rw [this]; exact ultrametric_norm_add_le_of_le₁₁ (T.on 0).2.1.1 ((norm_chordSumY_sub_le_radius T).trans hρ1.le))) hv hvn
  have hmuP : ChordShiftCoeff T ∈ Ph := by
    unfold ChordShiftCoeff
    rw [ringInverse_eq_of_mul_eq_one₃ hv]
    exact Subring.mul_mem _ (Subring.neg_mem _ (Subring.sub_mem _ (point_mem_rationalSeriesSubring T 0).1 (chordSumX_mem_rationalSeriesSubring T))) hvP
  have hgc : ChordSumFunction T W = (W.ψ T.y + W.C.c (ChordSumY T)) * zi.1 := by
    show (W.ψ T.y + W.C.c (ChordSumY T)) * Ring.inverse z1 = _
    rw [ringInverse_eq_of_mul_eq_one₃ hzi]
  have hycn : ‖ChordSumY T‖ ≤ 1 := by
    have : ChordSumY T = (T.p 0).2 + (ChordSumY T - (T.p 0).2) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₁₁ (T.on 0).2.1.1 ((norm_chordSumY_sub_le_radius T).trans hρ1.le)
  have hgcW : ChordSumFunction T W ∈ CoeffSubringSeries W.C Ph hPh := by
    rw [hgc]; exact Subring.mul_mem _ (Subring.add_mem _ (psi_y_mem_rationalDoubleSeriesSubring T W) (const_mem_rationalDoubleSeriesSubring W (chordSumY_mem_rationalSeriesSubring T))) zi.2
  have hgcn : ‖ChordSumFunction T W‖ ≤ 1 := by
    rw [hgc]
    exact norm_mul_le_of_le_one_of_le₄ (ultrametric_norm_add_le_of_le₁₁ ((norm_psi_le₂ W _).trans T.sh.1.2.2.2.1)
      ((norm_laurent_const_le W.C.toLr _).trans hycn)) hzin
  have huW : ChordShiftUnit T W ∈ CoeffSubringSeries W.C Ph hPh :=
    Subring.add_mem _ (Subring.one_mem _) (Subring.mul_mem _ (const_mem_rationalDoubleSeriesSubring W hmuP) hgcW)
  have hun : ‖ChordShiftUnit T W - 1‖ ≤ ρ := by
    show ‖1 + W.C.c (ChordShiftCoeff T) * ChordSumFunction T W - 1‖ ≤ ρ
    rw [add_sub_cancel_left, mul_comm]
    exact norm_mul_le_of_le_one_of_le₄ hgcn ((norm_laurent_const_le W.C.toLr _).trans (norm_chordShiftCoeff_le_radius T))
  set uT : CoeffSubringSeries W.C Ph hPh := ⟨ChordShiftUnit T W, huW⟩
  have ha1 : ChordLineQuotient T W = z1 * li.1 := by
    show z1 * Ring.inverse z2 = _
    rw [ringInverse_eq_of_mul_eq_one₃ hli]
  have hexp : (fun j => -(2 * (T.e j : ℤ))) + -(fun j => -(3 * (T.e j : ℤ))) = fun j => (T.e j : ℤ) := by
    funext j; simp only [Pi.add_apply, Pi.neg_apply]; ring
  set wT : CoeffSubringSeries W.C Ph hPh := w1 * y2 * uT
  set βT : CoeffSubringSeries W.C Ph hPh := β1 * β2i
  have hαT : (⟨z1, hz1W⟩ : CoeffSubringSeries W.C Ph hPh) * li * uT = DiscMonomial₃ LT (fun j => (T.e j : ℤ)) * βT * wT := by
    rw [he1, ← hexp, ← discMonomial_mul_discMonomial]
    simp only [li, βT, wT]
    ring
  have hα : ChordLineQuotient T W * ChordShiftUnit T W = W.C.of (fun j => Pi.single (T.e j : ℤ) 1) * βT.1 * wT.1 := by
    rw [ha1]
    have := congrArg Subtype.val hαT
    simp only [Subring.coe_mul] at this
    rw [this, coe_discMonomial_subring]
    rfl
  have hwr : ‖wT - 1‖ ≤ ρ := norm_mul_sub_one_le_of_near_one hρ1.le h1W (norm_mul_sub_one_le_of_near_one hρ1.le h1W hw1 hy2r) hun
  have hwn : ‖wT‖ ≤ 1 := norm_le_one_of_norm_sub_one_le₂ hρ1.le h1W hwr
  have hβn : ‖βT‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ hb1n hbi2n
  have hαn : ‖ChordLineQuotient T W * ChordShiftUnit T W‖ ≤ 1 := by
    rw [hα]
    exact norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_discMonomial_le_one₂ W.C.toLr _) hβn) hwn
  have hαW : ChordLineQuotient T W * ChordShiftUnit T W ∈ CoeffSubringSeries W.C Ph hPh := by
    rw [hα, show W.C.of (fun j => Pi.single (T.e j : ℤ) 1) = (DiscMonomial₃ LT (fun j => (T.e j : ℤ))).1 from
      (coe_discMonomial_subring W.C Ph hPh _).symm]
    exact Subring.mul_mem _ (Subring.mul_mem _ (DiscMonomial₃ LT _).2 βT.2) wT.2
  have hPs : ∀ x : CoeffSubringSeries W.C Ph hPh, HasNoNegativeCoeffs LT x → x.1 ∈ W.C.B := by
    intro x hx
    refine ((W.C.ft x.1).2.1).2 ?_
    funext p
    show W.C.co x.1 p.1 (-(p.2 + 1 : ℤ)) = 0
    have := hx p.1 (-(p.2 + 1 : ℤ)) (by omega)
    exact congrArg Subtype.val this
  refine ⟨wT.1, hwr, fun j n => ⟨⟨((W.C.nr _ 1 zero_le_one).1 hαn) j n, hαW j n⟩,
    ⟨((W.C.nr _ 1 zero_le_one).1 hwn) j n, wT.2 j n⟩⟩, βT.1, hPs βT (hasNoNegativeCoeffs_mul LT hp1 hpi2), ?_, hβn, hα⟩
  refine ⟨(β1i * β2).1, hPs _ (hasNoNegativeCoeffs_mul LT hpi1 hp2), ?_, norm_mul_le_of_le_one_of_le₄ hbi1n hb2n⟩
  have : βT * (β1i * β2) = 1 := by
    simp only [βT]
    linear_combination (β2 * β2i) * hb1 + hb2
  exact congrArg Subtype.val this

end PadicSections.G.LocalCurveModels
