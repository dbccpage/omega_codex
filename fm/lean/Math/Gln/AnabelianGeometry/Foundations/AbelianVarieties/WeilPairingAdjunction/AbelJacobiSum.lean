import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_abelJacobi_eq_class {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω} (hC0 : C.IsCurveModel)
    {T : ThetaVarietyData K Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (AJ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hAJ : ∀ V : C.CurvePlace₂, ∃ y : T.M, AJ V = ZarhinThetaJacobians.cl T y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf) :
    ∀ X : T.M, (i X : C.Dv).sum (fun V n => n • AJ V) = ZarhinThetaJacobians.cl T X := by
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.2.2.2.2.1
  have hdegadd : ∀ D₁ D₂ : C.Dv, B.HDiv.deg (D₁ + D₂) = B.HDiv.deg D₁ + B.HDiv.deg D₂ :=
    fun D₁ D₂ => map_add (B.degHom Ω C.F) D₁ D₂
  have claim : ∀ D : C.Dv, ∃ y : T.M, (i y : C.Dv) = D - (B.HDiv.deg D) • C.pnt C.inf ∧
      D.sum (fun V n => n • AJ V) = ZarhinThetaJacobians.cl T y := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_, ?_⟩
      · have : B.HDiv.deg (0 : C.Dv) = 0 := map_zero (B.degHom Ω C.F)
        rw [this, map_zero]; simp
      · simp
    | add D₁ D₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁, hs₁⟩ := h₁
      obtain ⟨y₂, hy₂, hs₂⟩ := h₂
      refine ⟨y₁ + y₂, ?_, ?_⟩
      · rw [map_add, AddSubgroup.coe_add, hy₁, hy₂, hdegadd, add_smul]; abel
      · rw [Finsupp.sum_add_index' (h := fun V n => n • AJ V) (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _), hs₁, hs₂]
        rfl
    | single V n =>
      obtain ⟨yV, hAJV, hiV⟩ := hAJ V
      refine ⟨n • yV, ?_, ?_⟩
      · have hd : B.HDiv.deg (Finsupp.single V n) = n := by
          unfold B.HDiv.deg
          rw [Finsupp.sum_single_index (by simp), hdeg1]; simp
        rw [map_zsmul, AddSubgroup.coe_zsmul, hiV, hd, smul_sub]
        unfold Cv.pnt
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      · rw [Finsupp.sum_single_index (h := fun V n => n • AJ V) (zero_smul ℤ _), hAJV]
        rfl
  intro X
  obtain ⟨y, hy, hs⟩ := claim (i X : C.Dv)
  have h0 : B.HDiv.deg (i X : C.Dv) = 0 := (i X).2
  rw [h0, zero_smul, sub_zero] at hy
  have : y = X := i.injective (Subtype.ext hy)
  rw [hs, this]

end PadicSections.G.Mv
