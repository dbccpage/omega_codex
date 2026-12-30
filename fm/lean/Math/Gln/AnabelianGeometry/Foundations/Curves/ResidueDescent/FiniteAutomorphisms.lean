import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointPushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem finiteDimensional_of_isFunField_algHom {Ω F F'' : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Field F''] [Algebra Ω F] [Algebra Ω F'']
    (hF : IsFunField Ω F) (hF'' : IsFunField Ω F'') (q₀ : F →ₐ[Ω] F'') :
    @FiniteDimensional F F'' _ _ (@Algebra.toModule _ _ _ _ q₀.toRingHom.toAlgebra) := by
  letI : Algebra F F'' := q₀.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F'' := IsScalarTower.of_algebraMap_eq (fun c => (q₀.commutes c).symm)
  obtain ⟨S, hS⟩ := hF''.1
  have hint : ∀ x ∈ (S : Set F''), IsIntegral F x := fun x _ => PadicSections.G.VBelowMap.integral hF hF'' q₀ x
  haveI : FiniteDimensional F (IntermediateField.adjoin F (S : Set F'')) := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin F (S : Set F'') = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin Ω (S : Set F'') := by rw [hS]; trivial
    have hle : IntermediateField.adjoin Ω (S : Set F'') ≤ (IntermediateField.adjoin F (S : Set F'')).restrictScalars Ω :=
      IntermediateField.adjoin_le_iff.2 (fun y hy => IntermediateField.subset_adjoin F _ hy)
    exact hle hx
  rw [htop] at this
  exact LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := F) (E := F'')).toLinearEquiv

theorem finite_algEquiv_comp_eq {Ω F F'' : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Field F''] [Algebra Ω F] [Algebra Ω F'']
    (hF : IsFunField Ω F) (hF'' : IsFunField Ω F'') (q₀ : F →ₐ[Ω] F'') :
    Finite {g : F'' ≃ₐ[Ω] F'' // (g : F'' →ₐ[Ω] F'').comp q₀ = q₀} := by
  letI : Algebra F F'' := q₀.toRingHom.toAlgebra
  haveI := finiteDimensional_of_isFunField_algHom hF hF'' q₀
  let φ : {g : F'' ≃ₐ[Ω] F'' // (g : F'' →ₐ[Ω] F'').comp q₀ = q₀} → (F'' ≃ₐ[F] F'') := fun g =>
    AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) (fun x => by
      have := congrArg (fun h : F →ₐ[Ω] F'' => h x) g.2
      simpa [RingHom.algebraMap_toAlgebra] using this)
  refine Finite.of_injective φ ?_
  intro g g' h
  apply Subtype.ext
  ext x
  have := congrArg (fun e : F'' ≃ₐ[F] F'' => e x) h
  simpa [φ] using this
end PadicSections.G.LocalCurveModels
