import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.GenericPointStep

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem degHom_point_divisor_eq_one {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hMd : C.IsCurveModelWithThetaCharacteristic) (V : C.CurvePlace₂) :
    B.degHom Ω C.F (C.pnt V) = 1 := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  show B.HDiv.deg (Finsupp.single V 1) = 1
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  have h1 := (PadicSections.V.CBaseT_base Ω C.F hMd.1.1).2.2.2.2.2.1 V
  simp [h1]

theorem pnt_sub_pnt_mem_Div0 {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hMd : C.IsCurveModelWithThetaCharacteristic) (V W : C.CurvePlace₂) :
    C.pnt V - C.pnt W ∈ B.DegreeZeroDivisors Ω C.F := by
  show B.degHom Ω C.F (C.pnt V - C.pnt W) = 0
  rw [map_sub, degHom_point_divisor_eq_one hU hMd, degHom_point_divisor_eq_one hU hMd, sub_self]

theorem gen_step (hJG : JacobianPointsPassToProducts) (hH0 : H0) (hGv : GenericValuesStatement) {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {C : Cv K Ω} {Φ : C.Frm}
    {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)}
    (hMd : C.IsCurveModelWithThetaCharacteristic) (hJd : C.IsJacobianData (k0 K k Ω) T Φ d η iJ) {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') :
    ∃ (n : ℕ) (P : C.CurvePlace₂) (z : T.M) (y : T'.M), C.IsGenericPointOver (k0 K k Ω) P ∧
      (iJ z : C.Dv) = C.pnt P - C.pnt C.inf ∧ p ^ n • u ∈ Hom k T T' ∧
      (p ^ n • u) (cl T z) = cl T' y ∧
      (T'.fl y : Set Ω) ⊆ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) := by
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hMd.1 (k0 K k Ω)).1 hcl.2
  set z : T.M := iJ.symm ⟨C.pnt P - C.pnt C.inf, pnt_sub_pnt_mem_Div0 hU hMd P C.inf⟩ with hzdef
  have hz : (iJ z : C.Dv) = C.pnt P - C.pnt C.inf := by simp [hzdef]
  have hG := hJG.1 p K k Ω hp hU h T hT C Φ d η iJ hMd hJd P hP z hz
  have hl : ¬ p ∣ 1 := by
    intro h1; exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨e, he⟩ := (hH0 p K k Ω hp hU h h' T T' hT hT' 1 _ _ 1 hG hl).2.1 u hu
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective ((p ^ e • u) (cl T z))
  refine ⟨e, P, z, y, hP, hz, he.1, hy.symm, ?_⟩
  exact he.2 0 y hy.symm

end PadicSections.G.GenericPointStep
