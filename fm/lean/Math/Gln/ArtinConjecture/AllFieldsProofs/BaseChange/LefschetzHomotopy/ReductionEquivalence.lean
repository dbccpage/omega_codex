import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.ConeEquivalence
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.FieldCone
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.ContractibleLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

variable {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

theorem exists_homotopyInverse_red (I : Ideal W) (hI : I ≠ ⊥) {C P : ChainComplex (ModuleCat.{0} W) ℕ}
    [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (P.X i)] (u : C ⟶ P)
    (hu : QuasiIso ((extendScalarsChainComplex (IsLocalRing.residue W)).map u)) :
    ∃ v : (extendScalarsChainComplex (Ideal.Quotient.mk I)).obj P ⟶ (extendScalarsChainComplex (Ideal.Quotient.mk I)).obj C,
      Nonempty (Homotopy (v ≫ (extendScalarsChainComplex (Ideal.Quotient.mk I)).map u) (𝟙 _)) ∧
      Nonempty (Homotopy ((extendScalarsChainComplex (Ideal.Quotient.mk I)).map u ≫ v) (𝟙 _)) := by
  classical
  let Z := HomologicalComplex.homotopyCofiber u
  have hZ : ∀ i, Module.Free W (Z.X i) := by
    intro i
    by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
    · let e := HomologicalComplex.homotopyCofiber.XIsoBiprod u i _ hi ≪≫
        ModuleCat.biprodIsoProd (C.X ((ComplexShape.down ℕ).next i)) (P.X i)
      exact Module.Free.of_equiv e.toLinearEquiv.symm
    · let e := HomologicalComplex.homotopyCofiber.XIso u i hi
      exact Module.Free.of_equiv e.toLinearEquiv.symm
  have hk : Nonempty (Homotopy (𝟙 ((extendScalarsChainComplex (IsLocalRing.residue W)).obj Z)) 0) := by
    haveI := hu
    obtain ⟨H⟩ := cofiber_contractible_of_quasiIso ((extendScalarsChainComplex (IsLocalRing.residue W)).map u)
    let e := HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso u
      (ModuleCat.extendScalars (IsLocalRing.residue W))
    exact ⟨(Homotopy.ofEq (by simp <;> rfl)).trans (((H.compRight e.inv).compLeft e.hom).trans (Homotopy.ofEq (by simp <;> rfl)))⟩
  obtain ⟨HI⟩ := contractible_red_of_residue I hI Z hk
  let e := HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso u
    (ModuleCat.extendScalars (Ideal.Quotient.mk I))
  have hc : Nonempty (Homotopy (𝟙 (HomologicalComplex.homotopyCofiber ((extendScalarsChainComplex (Ideal.Quotient.mk I)).map u))) 0) :=
    ⟨(Homotopy.ofEq (by simp <;> rfl)).trans (((HI.compRight e.hom).compLeft e.inv).trans (Homotopy.ofEq (by simp <;> rfl)))⟩
  exact exists_homotopyInverse_of_cofiber _ hc

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
