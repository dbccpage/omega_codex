import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.GeneralisedEigenspaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CohomologyPart
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.Burnside.Main
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums

section hom
variable {W : Type} [Fintype W] {V : W → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

def updateFactorAlgHom (w : W) : Module.End ℂ (V w) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] w, V w) :=
  AlgHom.ofLinearMap
    { toFun := upd w
      map_add' := fun a b => PiTensorProduct.map_update_add _ w a b
      map_smul' := fun a b => PiTensorProduct.map_update_smul _ w a b }
    (by
      show upd w 1 = 1
      simp [upd, Module.End.one_eq_id, Function.update_eq_self, PiTensorProduct.map_id])
    (fun a b => by
      show upd w (a * b) = upd w a * upd w b
      rw [upd, upd, upd, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      congr 1
      funext u
      by_cases h : u = w
      · subst h; simp
      · simp [Function.update_of_ne h])

theorem updateFactorAlgHom_apply (w : W) (T : Module.End ℂ (V w)) :
    updateFactorAlgHom w T = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) := rfl

theorem updateFactorAlgHom_comm {w w' : W} (h : w ≠ w') (X : Module.End ℂ (V w)) (X' : Module.End ℂ (V w')) :
    Commute (updateFactorAlgHom w X) (updateFactorAlgHom w' X') := by
  show updateFactorAlgHom w X * updateFactorAlgHom w' X' = updateFactorAlgHom w' X' * updateFactorAlgHom w X
  rw [updateFactorAlgHom_apply, updateFactorAlgHom_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp,
    ← PiTensorProduct.map_comp]
  congr 1
  funext u
  by_cases hu : u = w
  · subst hu; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne hu]

def tensorSecondFactorAlgHom (M Y : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup Y] [Module ℂ Y] :
    Module.End ℂ Y →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] Y) :=
  AlgHom.ofLinearMap (LinearMap.lTensorHom M) (by simp [Module.End.one_eq_id])
    (fun a b => by simp [Module.End.mul_eq_comp, LinearMap.lTensor_comp])

end hom

variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}

theorem lift_end {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
    {w : RamanujanSelberg.Pl D.K} (hw : w ∈ S) (σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hfd : FiniteDimensional ℂ (Fix σw (Uw w)))
    {Y1 Y0 : Type} [AddCommGroup Y1] [Module ℂ Y1] [AddCommGroup Y0] [Module ℂ Y0]
    (G1 : Y1 →ₗ[ℂ] HcV D U σ (D.β + 1)) (G0 : Y0 →ₗ[ℂ] HcV D U σ D.β)
    (hr : ∀ v, v ∈ GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1) ↔ ∃ y, G1 y = v)
    (ρ1 : Module.End ℂ (Fix σw (Uw w)) →ₐ[ℂ] Module.End ℂ Y1) (ρ0 : Module.End ℂ (Fix σw (Uw w)) →ₐ[ℂ] Module.End ℂ Y0)
    (h1 : ∀ (g : GL (Fin D.N) (w.adicCompletion D.K)) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) Tw,
      IsDoubleCosetHeckeOperator₃ D U σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) φ → ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σw (Uw w) g Tw → ∀ y,
        CohomologyEndomorphism₂ D U σ φ (D.β + 1) (G1 y) = G1 (ρ1 Tw y))
    (h0 : ∀ (g : GL (Fin D.N) (w.adicCompletion D.K)) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) Tw,
      IsDoubleCosetHeckeOperator₃ D U σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) φ → ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σw (Uw w) g Tw → ∀ y,
        CohomologyEndomorphism₂ D U σ φ D.β (G0 y) = G0 (ρ0 Tw y))
    (R : Module.End ℂ (Fix σw (Uw w))) :
    ∃ a ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A), (∀ y, a.1 (G1 y) = G1 (ρ1 R y)) ∧ ∀ y, a.2 (G0 y) = G0 (ρ0 R y) := by
  let Good : Subalgebra ℂ (Module.End ℂ (Fix σw (Uw w))) :=
    { carrier := {R | ∃ a ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A), (∀ y, a.1 (G1 y) = G1 (ρ1 R y)) ∧ ∀ y, a.2 (G0 y) = G0 (ρ0 R y)}
      mul_mem' := fun {R R'} ⟨a, ha, a1, a0⟩ ⟨b, hb, b1, b0⟩ => ⟨a * b, mul_mem ha hb, fun y => by simp [a1, b1], fun y => by simp [a0, b0]⟩
      add_mem' := fun {R R'} ⟨a, ha, a1, a0⟩ ⟨b, hb, b1, b0⟩ => ⟨a + b, add_mem ha hb, fun y => by simp [a1, b1], fun y => by simp [a0, b0]⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r, fun y => by simp [Algebra.algebraMap_eq_smul_one],
        fun y => by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hgen : ∀ g Tw, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σw (Uw w) g Tw → Tw ∈ Good := by
    intro g Tw hT
    obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g)
    refine ⟨(CohomologyEndomorphism₂ D U σ φ (D.β + 1), CohomologyEndomorphism₂ D U σ φ D.β), Algebra.subset_adjoin ⟨⟨ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g, φ, ?_, hφ, rfl⟩, ?_⟩,
      h1 g φ Tw hφ hT, h0 g φ Tw hφ hT⟩
    · intro u hu
      exact (ArtinGaloisProofs.GenEigenspaceTensorSums.comp_one_iff _ u).2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne (fun h : u = w => hu (h ▸ hw)) _)
    · intro x hx
      obtain ⟨y, rfl⟩ := (hr x).1 hx
      exact (hr _).2 ⟨_, (h1 g φ Tw hφ hT y).symm⟩
  have htop : Good = ⊤ := ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds _ Good fun W hW =>
    ArtinGalois.CuspidalOccurrence.locIrr_holds _ _ σw (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 W fun t T hT y hy => hW T (hgen t T hT) y hy
  exact (show R ∈ Good from htop ▸ Algebra.mem_top)

end ArtinGaloisProofs.GaloisOperatorSign
