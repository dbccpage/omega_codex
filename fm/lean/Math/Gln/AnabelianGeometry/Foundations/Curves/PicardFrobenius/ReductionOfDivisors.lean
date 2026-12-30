import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.IteratedPlaces
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.PointsInjective

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section RVc
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem co_neg_point {M : Type} [Field M] {b : M} {P : Pt b} {x y : M} (h : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (-P) x (-y) := by
  obtain ⟨h, rfl⟩ := h
  rw [WeierstrassCurve.Affine.Point.neg_some]
  have e : (LegendreAffineCurve b).negY x y = -y := by simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
  refine ⟨e ▸ ((WeierstrassCurve.Affine.nonsingular_neg (W' := LegendreAffineCurve b) x y).2 h), ?_⟩
  congr 1

theorem reduction_divisor_support (hy : IsConstantFieldExtension₂ κ F K L) {V : ValuationSubring K} (hV : IsRationalValuationSubring (k := κ) V)
    (r : HPlace K L → HPlace κ F) (hr : ∀ R P, IsCompositePlace V R P ↔ r R = P) (a : κ) (u0 : PtL a F) {x0 y0 : F}
    (hxy0 : HasAffineCoordinates₂ u0 x0 y0) (u : PtL (algebraMap κ K a) L) (hxy : HasAffineCoordinates₂ u (algebraMap F L x0) (algebraMap F L y0))
    (Q : Pt (algebraMap κ K a)) (Qb : Pt a) (xQ yQ : K) (xb yb : κ) (hQ : HasAffineCoordinates₂ Q xQ yQ) (hQb : HasAffineCoordinates₂ Qb xb yb)
    (hxV : xQ ∈ V) (hyV : yQ ∈ V) (hx1 : V.valuation (xQ - algebraMap κ K xb) < 1)
    (hy1 : V.valuation (yQ - algebraMap κ K yb) < 1) (EQ : HDiv K L) (hEQ : IsPointPullback _ u Q EQ) (Rb : HPlace κ F)
    (hR : (EQ.mapDomain r) Rb ≠ 0) : vp a u0 Rb = Qb := by
  have hc := hy.2.2.2.2.2.1
  obtain ⟨R, hRs, hRr⟩ : ∃ R ∈ EQ.support, r R = Rb := by
    have := Finsupp.mapDomain_support (f := r) (Finsupp.mem_support_iff.2 hR)
    exact Finset.mem_image.1 this
  have hvp : vp _ u R = Q := by
    by_contra hne
    exact (Finsupp.mem_support_iff.1 hRs) ((hEQ R).1 hne)
  have hQ0 : Q ≠ 0 := ConstantExtensionPoints.ne_zero_of_coords₃ hQ
  obtain ⟨x', y', hx', hy', hco⟩ := PadicSections.G.LtL_T0_A.exists_coords_valueAtPlace_of_ne_zero R hxy (hvp ▸ hQ0)
  rw [hvp] at hco
  obtain ⟨rfl, rfl⟩ := PadicSections.G.LtL_TR_A.co_eq hco hQ
  have hcm : IsCompositePlace V R Rb := (hr R Rb).2 hRr
  have hxb := val_of_isCompositePlace hc hcm hx' hxV (hV.2.1 xb) hx1
  have hyb := val_of_isCompositePlace hc hcm hy' hyV (hV.2.1 yb) hy1
  exact PadicSections.G.LtL_T0_A.vp_eq_of_val_coords Rb hxy0 hxb hyb hQb

theorem reduction_pullback_divisor (hE3 : E3) (hCR : ConstantReductionOfDivisors) (hy : IsConstantFieldExtension₂ κ F K L) {V : ValuationSubring K}
    (hV : IsRationalValuationSubring (k := κ) V) (r : HPlace K L → HPlace κ F) (hr : ∀ R P, IsCompositePlace V R P ↔ r R = P)
    (a : κ) (ha : IsLegendreParameter a) (u0 : PtL a F) (hu0 : IsNonconstantPoint a u0)
    (hNcu : IsNonconstantPoint (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0 :
      PtL (algebraMap κ K a) L))
    (Ez0 : HDiv κ F) (hEz0 : IsPointPullback a u0 0 Ez0) (Ez : HDiv K L)
    (hEz : IsPointPullback _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0 :
      PtL (algebraMap κ K a) L) 0 Ez) (hzr : Ez.mapDomain r = Ez0)
    (P : Pt (algebraMap κ K a)) (Pb0 : Pt a) (xP yP : K) (xb yb : κ) (hP : HasAffineCoordinates₂ P xP yP) (hPb : HasAffineCoordinates₂ Pb0 xb yb)
    (hxV : xP ∈ V) (hyV : yP ∈ V) (hx1 : V.valuation (xP - algebraMap κ K xb) < 1)
    (hy1 : V.valuation (yP - algebraMap κ K yb) < 1) (h2 : 2 • Pb0 ≠ 0)
    (E : HDiv K L) (hE : IsPointPullback _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0 :
      PtL (algebraMap κ K a) L) P E) (E0 : HDiv κ F) (hE0 : IsPointPullback a u0 Pb0 E0) : E.mapDomain r = E0 := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, -, -⟩ := id hy
  have := hk
  have := hK
  set u : PtL (algebraMap κ K a) L := im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0
    with hudef
  rcases PadicSections.G.LtL_TR_A.co_cases u0 with h0 | ⟨x0, y0, hxy0⟩
  · exact absurd ⟨0, by rw [h0, PadicSections.G.LtL_T0_A.constantPoint_zero₂]⟩ hu0
  have hxy : HasAffineCoordinates₂ u (algebraMap F L x0) (algebraMap F L y0) := by
    obtain ⟨h, e⟩ := hxy0
    obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hc a) h
    exact ⟨h', by rw [hudef, e, e']⟩
  have hnP := co_neg_point hP
  have hnPb := co_neg_point hPb
  obtain ⟨hex, -, -, hdv⟩ := hE3 K L _ hL (PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap ha) u hNcu
  obtain ⟨E', hE', -⟩ := hex (-P)
  have hdvK := (hdv _ _ 0 0 P (-P) E E' Ez Ez hxy hE hE' (by rw [add_neg_cancel, neg_zero]; exact hEz) hEz
    xP yP xP (-yP) hP hnP).1 rfl
  obtain ⟨eq_zero_of_refineMap_eq_zero_of_cocycle, -, -, hdv0⟩ := hE3 κ F a hF ha u0 hu0
  obtain ⟨E0', hE0', -⟩ := eq_zero_of_refineMap_eq_zero_of_cocycle (-Pb0)
  have hdv0' := (hdv0 _ _ 0 0 Pb0 (-Pb0) E0 E0' Ez0 Ez0 hxy0 hE0 hE0' (by rw [add_neg_cancel, neg_zero]; exact hEz0)
    hEz0 xb yb xb (-yb) hPb hnPb).1 rfl
  have hxneg : V.valuation (-xP - algebraMap κ K (-xb)) < 1 := by
    rw [map_neg, show -xP - -algebraMap κ K xb = -(xP - algebraMap κ K xb) by ring, Valuation.map_neg]
    exact hx1
  have hyneg : V.valuation (-yP - algebraMap κ K (-yb)) < 1 := by
    rw [map_neg, show -yP - -algebraMap κ K yb = -(yP - algebraMap κ K yb) by ring, Valuation.map_neg]
    exact hy1
  have hcr := (hCR κ K F L hk hK hF hL hCS hc V hV.1 hV.2.1 hV.2.2).2 2 ![1, -xP] ![1, -xb] ![x0, 1]
    (E + E' - 2 • Ez) (E0 + E0' - 2 • Ez0) (fun q => by
      fin_cases q
      · simp
      · exact hxneg)
    (by convert hdvK using 1; simp [Fin.sum_univ_two, Algebra.smul_def]; ring)
    (by convert hdv0' using 1; simp [Fin.sum_univ_two, Algebra.smul_def]; ring)
  have hred : (E + E' - 2 • Ez).mapDomain r = E0 + E0' - 2 • Ez0 :=
    ((divisor_reduction_iff_eq_mapDomain V r hr _ _).1 hcr).symm
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_add, two_nsmul, Finsupp.mapDomain_add, hzr, ← two_nsmul]
    at hred
  have hsum : E.mapDomain r + E'.mapDomain r = E0 + E0' := by
    have := congrArg (· + 2 • Ez0) hred
    simpa using this
  have hsP := reduction_divisor_support hy hV r hr a u0 hxy0 u hxy P Pb0 xP yP xb yb hP hPb hxV hyV hx1 hy1 E hE
  have hsnP := reduction_divisor_support hy hV r hr a u0 hxy0 u hxy (-P) (-Pb0) xP (-yP) xb (-yb) hnP hnPb hxV
    (V.neg_mem _ hyV) hx1 hyneg E' hE'
  ext Rb
  have hs := congrArg (fun D => D Rb) hsum
  simp only [Finsupp.add_apply] at hs
  by_cases hv : vp a u0 Rb = Pb0
  · have hne : vp a u0 Rb ≠ -Pb0 := by
      intro h
      apply h2
      have e : Pb0 = -Pb0 := hv.symm.trans h
      rw [two_nsmul]
      nth_rewrite 2 [e]
      exact add_neg_cancel Pb0
    have h1 : (E'.mapDomain r) Rb = 0 := by
      by_contra h
      exact hne (hsnP Rb h)
    have h3 : E0' Rb = 0 := (hE0' Rb).1 hne
    omega
  · have h1 : (E.mapDomain r) Rb = 0 := by
      by_contra h
      exact hv (hsP Rb h)
    have h3 : E0 Rb = 0 := (hE0 Rb).1 hv
    rw [h1, h3]

end RVc
end PadicSections.G.LocalCurveModels
