import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Reductions
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Composita
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Basis

noncomputable section

open Classical

namespace PadicSections.G.JacobianDataUnderBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin PadicSections.G.JacobianBaseChangeParts PadicSections.G.PointsUnderBaseChange
  PadicSections.G.ModelUnderBaseChange PadicSections.G.ReductionsUnderBaseChange PadicSections.G.CoordinateSeparation

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem curve_field_algebraicBaseChange_eq (C : Cv K Ω) (hC : C.IsCurveModel) (hC' : (Cv.curveAlgebraicBaseChange k C).IsCurveModel) (L : IntermediateField k Ω) :
    (Cv.curveAlgebraicBaseChange k C).RationalRiemannRochSpan L = C.RationalRiemannRochSpan (L.restrictScalars K) := by
  obtain ⟨s, hs, hb, hsp⟩ := RationalBasisExistence.basis_exists C hC
  have hs' : s ⊆ (B.LSp ((Cv.curveAlgebraicBaseChange k C).nInf (3 * (Cv.curveAlgebraicBaseChange k C).g)) : Set (Cv.curveAlgebraicBaseChange k C).F) ∩ ((Cv.curveAlgebraicBaseChange k C).F₀ : Set (Cv.curveAlgebraicBaseChange k C).F) :=
    fun x hx => ⟨(hs hx).1, f0_le C (hs hx).2⟩
  have e1 := RationalBasisExistence.Fb_eq_FbG (Cv.curveAlgebraicBaseChange k C) hC' hs' hb hsp L
  have e2 := RationalBasisExistence.Fb_eq_FbG C hC hs hb hsp (L.restrictScalars K)
  rw [e1, e2]
  rfl

theorem fl_constantExtension_eq_adjoin (hFl0 : CurveWithFormSixthStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (hC' : (Cv.curveAlgebraicBaseChange k C).IsCurveModel) (Y : C.Dv) (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) :
    (Cv.curveAlgebraicBaseChange k C).fl Y = IntermediateField.adjoin k (C.fl Y : Set Ω) := by
  have hK := fun L' => (hFl0 p K k Ω hp hU C hC L' Y hY).2
  have hk := fun L => (hFl0 p k k Ω hp (um_self_of_um hU) (Cv.curveAlgebraicBaseChange k C) hC' L Y hY).2
  have hP : ∀ L : IntermediateField k Ω,
      ((Cv.curveAlgebraicBaseChange k C).RiemannRochProductSpace Y = Submodule.span Ω (((Cv.curveAlgebraicBaseChange k C).RiemannRochProductSpace Y : Set (Cv.curveAlgebraicBaseChange k C).F) ∩ (Cv.curveAlgebraicBaseChange k C).RationalRiemannRochSpan L)) ↔
      (C.RiemannRochProductSpace Y = Submodule.span Ω ((C.RiemannRochProductSpace Y : Set C.F) ∩ C.RationalRiemannRochSpan (L.restrictScalars K))) := by
    intro L
    rw [curve_field_algebraicBaseChange_eq C hC hC' L]
    exact Iff.rfl
  apply le_antisymm
  · exact (hk _).2 ((hP _).2 ((hK _).1 (le_up (C.fl Y))))
  · exact (le_up_iff _ _).2 ((hK _).2 ((hP _).1 ((hk _).1 le_rfl)))

theorem jacobianStableUnderBaseChange_of (hPv : PlaceDivisorSecondStatement) (hLD : PlaceDivisorFirstStatement) (hFl0 : CurveWithFormSixthStatement) : JacobianStableUnderBaseChange := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T Φ d η i hJ Φ' ht hlt hD
  have hC' := modelStableUnderBaseChange_of hPv hLD p K k Ω hp hU C hC
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hJ
  refine ⟨isRationalFrame_up C Φ Φ' ht hD j1, theta_zero_baseChange C Φ Φ' d ht hlt hD j2, evC_constantExtension hU C d η j3, j4, j5,
    fun σ X => j6 (restrictScalarsAutHom K k Ω σ) X, fun X => ?_, fun s hs => ?_⟩
  · show IntermediateField.adjoin k (T.fl X : Set Ω) = (Cv.curveAlgebraicBaseChange k C).fl (i X : C.Dv)
    rw [j7 X, fl_constantExtension_eq_adjoin hFl0 hp hU C hC hC' (i X : C.Dv) (i X).2]
  · obtain ⟨u, rd, rp, hr, hr2⟩ := j8 s ((ov_k0_self_iff s).1 hs)
    exact ⟨u, rd, rp, rj_constantExtension C s u rd rp hr, hr2⟩

end PadicSections.G.JacobianDataUnderBaseChange
