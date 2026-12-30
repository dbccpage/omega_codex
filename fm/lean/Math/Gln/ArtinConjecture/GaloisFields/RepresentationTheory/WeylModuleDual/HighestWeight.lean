import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Assembly
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.OuterTwist
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

theorem hwB_eq (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (i : Fin D.N) :
    ArtinGalois.CoefficientLatticeShape.hwB J D i = -(((J.b : ℤ) - i.val) - J.κ * ((J.b : ℤ) - i.val)) := by
  have hN : D.N = 2 * J.b + 1 := J.hp
  have e : ((D.N : ℤ) + 1) / 2 = J.b + 1 := by rw [hN]; push_cast; omega
  simp only [ArtinGalois.CoefficientLatticeShape.hwB]
  rw [e]
  ring

theorem a_rev (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (i : Fin D.N) :
    (((J.b : ℤ) - (Fin.rev i).val) - J.κ * ((J.b : ℤ) - (Fin.rev i).val)) =
      -(((J.b : ℤ) - i.val) - J.κ * ((J.b : ℤ) - i.val)) := by
  have hN : D.N = 2 * J.b + 1 := J.hp
  have hi := i.isLt
  have hr : ((Fin.rev i).val : ℤ) = 2 * J.b - i.val := by
    rw [Fin.val_rev]; omega
  rw [hr]
  ring

end ArtinGaloisProofs.HighestWeightTensorLattice

theorem ArtinGalois.CoefficientLatticeShape.weylDualHighestWeight_holds : ArtinGalois.CoefficientLatticeShape.WeylDualHighestWeight := by
  unfold ArtinGalois.CoefficientLatticeShape.WeylDualHighestWeight
  intro J D W0
  refine ⟨ArtinGaloisProofs.HighestWeightTensorLattice.dW W0, ArtinGaloisProofs.HighestWeightTensorLattice.βW W0,
    ArtinGaloisProofs.HighestWeightTensorLattice.ξC W0 (algebraMap (PadicAlgCl J.p) ℂ_[J.p]),
    ArtinGaloisProofs.HighestWeightTensorLattice.ξθ W0 (algebraMap (PadicAlgCl J.p) ℂ_[J.p]),
    ArtinGaloisProofs.HighestWeightTensorLattice.isHW_neg_xiC W0 _ _ (ArtinGaloisProofs.HighestWeightTensorLattice.hwB_eq J D),
    ArtinGaloisProofs.HighestWeightTensorLattice.isHW_neg_xiTheta_of_rev W0 _ _ (ArtinGaloisProofs.HighestWeightTensorLattice.hwB_eq J D) (ArtinGaloisProofs.HighestWeightTensorLattice.a_rev J D), fun h i j => ⟨?_, ?_⟩⟩
  · have hl := ArtinGaloisProofs.HighestWeightTensorLattice.link W0 h i j (W0.stab h _ (ArtinGaloisProofs.HighestWeightTensorLattice.βW W0 j).2)
    rw [ArtinGaloisProofs.HighestWeightTensorLattice.ξC_spec]
    exact congrArg (fun x : PadicAlgCl J.p => (x : ℂ_[J.p])) hl
  · have hl := ArtinGaloisProofs.HighestWeightTensorLattice.link W0 (inverseTransposeHom₄ h) i j (W0.stab (inverseTransposeHom₄ h) _ (ArtinGaloisProofs.HighestWeightTensorLattice.βW W0 j).2)
    rw [ArtinGaloisProofs.HighestWeightTensorLattice.ξθ_spec]
    exact congrArg (fun x : PadicAlgCl J.p => (x : ℂ_[J.p])) hl
