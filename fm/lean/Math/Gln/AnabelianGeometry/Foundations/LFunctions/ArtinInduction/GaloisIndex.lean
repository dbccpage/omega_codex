import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem fixingSubgroupIndexEqDegree_holds : FixingSubgroupIndexEqDegree := by
  intro K _ E hfd hsep
  let A := HE.Cl K
  letI act : MulAction (A ≃ₐ[K] A) (E →ₐ[K] A) :=
    { smul := fun σ φ => (σ : A →ₐ[K] A).comp φ
      one_smul := fun φ => AlgHom.ext fun _ => rfl
      mul_smul := fun σ τ φ => AlgHom.ext fun _ => rfl }
  have hnorm : Normal K A := IsAlgClosure.normal K A
  have hstab : MulAction.stabilizer (A ≃ₐ[K] A) E.val = E.fixingSubgroup := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have := congrArg (fun f : E →ₐ[K] A => f ⟨x, hx⟩) h
      exact this
    · intro h
      exact AlgHom.ext fun x => h x x.2
  have horb : MulAction.orbit (A ≃ₐ[K] A) E.val = Set.univ := by
    refine Set.eq_univ_of_forall fun φ => ?_
    let σ0 : A →ₐ[K] A := φ.liftNormal A
    let σ : A ≃ₐ[K] A := AlgEquiv.ofBijective σ0 (Algebra.IsAlgebraic.algHom_bijective σ0)
    refine ⟨σ, AlgHom.ext fun x => ?_⟩
    show σ0 (x : A) = φ x
    exact AlgHom.liftNormal_commutes φ A x
  rw [← hstab, MulAction.index_stabilizer, horb, Set.ncard_univ]
  exact AlgHom.natCard_of_splits K E A fun x => IsAlgClosed.splits _

end FunctionFieldLFunctionRoots
end G
end PadicSections
