import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.LevelsAndCoefficients
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem basis_nat {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W))
    {A R : Type} [CommRing A] [Algebra O A] [CommRing R] [Algebra O R] {d : ℕ} (b : Module.Basis (Fin d) O Lt)
    (φ : A →+* R) (bc : A →ₗ[O] R) (hbc : ∀ a, bc a = φ a)
    (hφ : ∀ o, φ (algebraMap O A o) = algebraMap O R o) (x : TensorProduct O A Lt) :
    (Algebra.TensorProduct.basis R b).equivFun (LinearMap.rTensor Lt bc x) =
      fun k => φ ((Algebra.TensorProduct.basis A b).equivFun x k) := by
  induction x using TensorProduct.induction_on with
  | zero => funext k; simp
  | tmul a v =>
    funext k
    simp [Algebra.smul_def, hbc, hφ, map_mul]
  | add x y hx hy =>
    funext k
    simp only [map_add, hx, hy, Pi.add_apply]

set_option maxHeartbeats 800000 in
theorem twNat {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W))
    {A : Type} [CommRing A] (ι : O →+* A) {U : Type} [Monoid U] (act : U →* PadicGeneralLinearProduct D)
    (hp : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) (εA : U →* Aˣ) {d : ℕ} (b : Module.Basis (Fin d) O Lt) :
    ∃ M : U →* Matrix (Fin d) (Fin d) A, ∀ (R : Type) [CommRing R] [Algebra O R] (φ : A →+* R),
      (∀ o, φ (ι o) = algebraMap O R o) → ∀ ε : U → Rˣ, (∀ u, Units.map φ.toMonoidHom (εA u) = ε u) →
      ∀ u x, (Algebra.TensorProduct.basis R b).equivFun (twRep Lt R act ε u x) =
        ((M u).map φ) *ᵥ ((Algebra.TensorProduct.basis R b).equivFun x) := by
  let T : U →* Module.End O Lt :=
    { toFun := fun u => ((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (hp u)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun u v => LinearMap.ext fun x => Subtype.ext (by
        show WeylModulePadicRepresentation W (act (u * v)) (x : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (act u) (WeylModulePadicRepresentation W (act v) x)
        rw [map_mul, map_mul]; rfl) }
  let G := ((ι.mapMatrix (m := Fin d)).toMonoidHom.comp
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom).comp T
  refine ⟨ArtinGaloisProofs.NaturalModelLevels.smulHom εA G, fun R _ _ φ hφ ε hε u x => ?_⟩
  have hH : TwIsAct Lt R act ε := ArtinGaloisProofs.TwistedLevelAction.twIsAct_of Lt R act ε hp (map_one act) (map_mul act)
    (by rw [← hε, map_one, map_one]) (fun u v => by rw [← hε, ← hε, ← hε, map_mul, map_mul])
  have key : twRep Lt R act ε u = (ε u : R) • LinearMap.baseChange R (T u) := by
    unfold twRep
    rw [dif_pos ⟨hH.2.1, hH.2.2⟩]
    show twAct Lt R act ε u = _
    unfold twAct
    rw [dif_pos (hp u)]
    rfl
  have hM : (ArtinGaloisProofs.NaturalModelLevels.smulHom εA G u).map φ = (ε u : R) • (LinearMap.toMatrix b b (T u)).map (algebraMap O R) := by
    ext a a'
    simp [ArtinGaloisProofs.NaturalModelLevels.smulHom, G, hφ, ← hε, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [key, LinearMap.smul_apply, hM, Matrix.smul_mulVec, map_smul, ← LinearMap.toMatrix_baseChange]
  congr 1
  exact (LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis R b) (Algebra.TensorProduct.basis R b)
    (LinearMap.baseChange R (T u)) x).symm

end ArtinGaloisProofs.CochainMatrixModelNaturality
