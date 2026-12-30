import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.AdelicGaloisExtension
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.ActionOnCoefficients
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

def psiOf {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    (σ : Representation R (GL (Fin D.N) D.K) M) (α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (J : M →ₗ[R] M) (hA : ∀ δ, Ah (iK D δ) = iK D (α δ)) (hU : ∀ u ∈ U, Ah u ∈ U)
    (hJ : ∀ δ v, J (σ (α δ) v) = σ δ (J v)) :
    Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) :=
  Rep.ofHom ⟨{ toFun := fun F => ⟨fun x => J ((F : LevelInvariantFunctions₂ D (R := R) (M := M) U).1 (Ah x)), fun u hu x => by
                 show J (F.1 (Ah (x * u))) = J (F.1 (Ah x))
                 rw [map_mul, F.2 (Ah u) (hU u hu)]⟩
               map_add' := fun F F' => Subtype.ext (funext fun x => map_add J _ _)
               map_smul' := fun r F => Subtype.ext (funext fun x => map_smul J r _) },
    fun δ => LinearMap.ext fun F => Subtype.ext (funext fun x => by
      show J (σ (α δ) (F.1 ((iK D (α δ))⁻¹ * Ah x))) = σ δ (J (F.1 (Ah ((iK D δ)⁻¹ * x))))
      rw [hJ, map_mul, map_inv, hA])⟩

theorem latticeBaseChangeMap_baseChange (c : Coef B) (W0 : BasicWeightData D) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0) (m : LatticeScalarExtension W0 (c := c)) :
    latticeBaseChangeMap W0 (LinearMap.baseChange (Ql B.p) ((P.restrictScalars c.O).restrict hP) m) = P (latticeBaseChangeMap W0 m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [latticeBaseChangeMap]; rfl
  | add x y hx hy => simp [hx, hy]

theorem factorPermutation_intertwines_rational_action (hRep : GalVRep) (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (a a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExt D γ hγ a) (ha' : AdExt D γ⁻¹ hγ' a') (δ : GL (Fin D.N) D.K) (v : AmbientWeightTensorSpace (WFb W0)) :
    ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ (weylModuleRationalRepresentation D (WFb W0) (gK D γ⁻¹ hγ' δ) v) =
      weylModuleRationalRepresentation D (WFb W0) δ (ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ v) := by
  have e : ∀ x : GL (Fin D.N) D.K, pPart D (iK D x) = diagonalPadicEmbedding D x := fun x =>
    funext fun w => Units.ext (Matrix.ext fun i j => rfl)
  have h := hRep B D W0 γ hγ a _ (iK D (gK D γ⁻¹ hγ' δ)) ha (ArtinGaloisProofs.LatticePermutationAction.isPermV_factorPermutationEquiv W0 γ hγ) v
  rw [← adelic_galois_action_diagonalEmbedding γ⁻¹ hγ' a' ha'.1, adelic_galois_action_inv_cancel γ hγ hγ' a a' ha ha', adelic_galois_action_diagonalEmbedding γ⁻¹ hγ' a' ha'.1, e, e] at h
  exact h

end ArtinGaloisProofs.NebentypusGaloisInvariance
