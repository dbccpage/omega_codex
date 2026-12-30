import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Pairing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic

noncomputable section

open Classical

namespace PadicSections.G.AdjointInclusions

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg PadicSections.G.HeightPairingSymmetry PadicSections.G.Stability₂ PadicSections.G.HomClosureProperties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h h' : ℕ} {T T' : ThetaVarietyData K Ω}

theorem height_add_sub_eq_of_class_eq (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {τ : Ω}
    (htr : Transcendental k τ) {a a' b : T.M} (ha : IsAlgebraicOverSimpleExtension k T τ a) (hb : IsAlgebraicOverSimpleExtension k T τ b)
    (hc : cl T a = cl T a') :
    ht k T τ (a + b) = ht k T τ (a' + b) ∧ ht k T τ (a - b) = ht k T τ (a' - b) := by
  have ha' := Ov_of_cl_eq hT ha hc
  refine ⟨hinv hHt hp hU hT htr (definedOverCurve_add hT ha hb) (definedOverCurve_add hT ha' hb) (by rw [class_add, class_add, hc]),
    hinv hHt hp hU hT htr (definedOverCurve_sub hT ha hb) (definedOverCurve_sub hT ha' hb) (by rw [cls, cls, hc])⟩

theorem ad_inl (hHt : HeightStatement) (hHtp : HeightAdditiveOnProducts) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') : IsHeightPairingAdjoint k (jInl T T') (jFst T T') := by
  refine ⟨jInl_mem_Hom (St_of_OK hT) (St_of_OK hT'), jFst_mem_Hom (St_of_OK hT),
    fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  have e1' : cl (T.prod T') ((y, 0) : T.M × T'.M) = cl (T.prod T') v' := e1
  have e2' : cl T y'.1 = cl T v := e2
  have d := AddSubgroup.mem_prod.1 (QuotientAddGroup.eq_iff_sub_mem.1 e1')
  have c1 : cl T v'.1 = cl T y := (QuotientAddGroup.eq_iff_sub_mem.2 d.1).symm
  have c2 : cl T' v'.2 = cl T' 0 := (QuotientAddGroup.eq_iff_sub_mem.2 d.2).symm
  obtain ⟨o1, o2⟩ := definedOverCurve_prod_iff.1 hy'
  have ov1 := Ov_of_cl_eq hT hy c1.symm
  have ov2 := Ov_of_cl_eq hT' (definedOverCurve_zero hT' τ) c2.symm
  have P1 : ht k (T.prod T') τ (v' + y') = ht k T τ (v'.1 + y'.1) + ht k T' τ (v'.2 + y'.2) :=
    hHtp p K k Ω hp hU h h' T T' hT hT' τ htr _ _ (definedOverCurve_add hT ov1 o1) (definedOverCurve_add hT' ov2 o2)
  have P2 : ht k (T.prod T') τ (v' - y') = ht k T τ (v'.1 - y'.1) + ht k T' τ (v'.2 - y'.2) :=
    hHtp p K k Ω hp hU h h' T T' hT hT' τ htr _ _ (definedOverCurve_sub hT ov1 o1) (definedOverCurve_sub hT' ov2 o2)
  have Q1 := height_add_sub_eq_of_class_eq hHt hp hU hT htr ov1 o1 c1
  have Q2 := height_add_sub_eq_of_class_eq hHt hp hU hT' htr ov2 o2 c2
  rw [zero_add, zero_sub, hneg hHt hp hU hT' htr o2] at Q2
  change HeightDifferencePairing k (T.prod T') τ v' y' = HeightDifferencePairing k T τ y v
  rw [← heightPairing_congr_class_right hHt hp hU hT htr hy o1 e2']
  simp only [HeightDifferencePairing]
  rw [P1, P2, Q1.1, Q1.2, Q2.1, Q2.2]
  ring

theorem ad_inr (hHt : HeightStatement) (hHtp : HeightAdditiveOnProducts) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') : IsHeightPairingAdjoint k (jInr T T') (jSnd T T') := by
  refine ⟨jInr_mem_Hom (St_of_OK hT) (St_of_OK hT'), jSnd_mem_Hom (St_of_OK hT'),
    fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  have e1' : cl (T.prod T') ((0, y) : T.M × T'.M) = cl (T.prod T') v' := e1
  have e2' : cl T' y'.2 = cl T' v := e2
  have d := AddSubgroup.mem_prod.1 (QuotientAddGroup.eq_iff_sub_mem.1 e1')
  have c1 : cl T v'.1 = cl T 0 := (QuotientAddGroup.eq_iff_sub_mem.2 d.1).symm
  have c2 : cl T' v'.2 = cl T' y := (QuotientAddGroup.eq_iff_sub_mem.2 d.2).symm
  obtain ⟨o1, o2⟩ := definedOverCurve_prod_iff.1 hy'
  have ov1 := Ov_of_cl_eq hT (definedOverCurve_zero hT τ) c1.symm
  have ov2 := Ov_of_cl_eq hT' hy c2.symm
  have P1 : ht k (T.prod T') τ (v' + y') = ht k T τ (v'.1 + y'.1) + ht k T' τ (v'.2 + y'.2) :=
    hHtp p K k Ω hp hU h h' T T' hT hT' τ htr _ _ (definedOverCurve_add hT ov1 o1) (definedOverCurve_add hT' ov2 o2)
  have P2 : ht k (T.prod T') τ (v' - y') = ht k T τ (v'.1 - y'.1) + ht k T' τ (v'.2 - y'.2) :=
    hHtp p K k Ω hp hU h h' T T' hT hT' τ htr _ _ (definedOverCurve_sub hT ov1 o1) (definedOverCurve_sub hT' ov2 o2)
  have Q1 := height_add_sub_eq_of_class_eq hHt hp hU hT htr ov1 o1 c1
  have Q2 := height_add_sub_eq_of_class_eq hHt hp hU hT' htr ov2 o2 c2
  rw [zero_add, zero_sub, hneg hHt hp hU hT htr o1] at Q1
  change HeightDifferencePairing k (T.prod T') τ v' y' = HeightDifferencePairing k T' τ y v
  rw [← heightPairing_congr_class_right hHt hp hU hT' htr hy o2 e2']
  simp only [HeightDifferencePairing]
  rw [P1, P2, Q1.1, Q1.2, Q2.1, Q2.2]
  ring

end PadicSections.G.AdjointInclusions
