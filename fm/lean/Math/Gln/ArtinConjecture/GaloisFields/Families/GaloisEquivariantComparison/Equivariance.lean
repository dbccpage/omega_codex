import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.NebentypusInvariance
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.CohomologyPullback
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.OperatorOnFunctions
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp] {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp}

theorem phi_gal (hRep : GalVRep) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0))
    (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (hΦ : IsPhi W0 f cc U' σp k Φ)
    (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (a a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExt D γ hγ a) (ha' : AdExt D γ⁻¹ hγ' a')
    (φp : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
    (hφp : IsGalOpF W0 f cc γ hγ hγ' φp) (Jp : Mp →ₗ[Ql B.p] Mp)
    (hkJ : ∀ v, ((k (Jp v) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ (k v).1)
    (F : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) (g : FiniteAdelicGL₁₁ D) :
    (Φ.hom (φp.hom.toLinearMap F) : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U').1 g =
      Jp ((Φ.hom F : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U').1 (gA D a' γ⁻¹ g)) := by
  apply k.injective
  apply Subtype.ext
  rw [hkJ, hΦ F (gA D a' γ⁻¹ g)]
  refine (hΦ (φp.hom.toLinearMap F) g).trans ?_
  have hflip : gA D a γ (gA D a' γ⁻¹ g) = g := adelic_galois_action_inv_cancel γ hγ hγ' a a' ha ha' g
  have h := hφp a (ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ).toLinearMap (ArtinGaloisProofs.LatticePermutationAction.PP_mem_descendedBasicLattice c W0 γ hγ) ha.1 ha.2
    (ArtinGaloisProofs.LatticePermutationAction.isPermV_factorPermutationEquiv W0 γ hγ) F (gA D a' γ⁻¹ g)
  rw [hflip] at h
  refine (congrArg (fun m => WeylModulePadicRepresentation (WFb W0) (pPart D g) (latticeBaseChangeMap W0 m)) h).trans ?_
  rw [latticeBaseChangeMap_baseChange]
  have hr := hRep B D W0 γ hγ a _ (gA D a' γ⁻¹ g) ha (ArtinGaloisProofs.LatticePermutationAction.isPermV_factorPermutationEquiv W0 γ hγ)
    (latticeBaseChangeMap W0 (F.1 (gA D a' γ⁻¹ g)))
  rw [hflip] at hr
  exact hr.symm

theorem e_gal (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp))
    (s : Mp ≃+ M) (sl : ∀ (a : Ql B.p) x, s (a • x) = B.iC a • s x) (eq : ∀ γ x, s (σp γ x) = σ γ (s x))
    (α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (hA : ∀ δ, Ah (iK D δ) = iK D (α δ)) (hU : ∀ u ∈ U', Ah u ∈ U')
    (Jp : Mp →ₗ[Ql B.p] Mp) (hJp : ∀ δ v, Jp (σp (α δ) v) = σp δ (Jp v))
    (J : M →ₗ[ℂ] M) (hJ : ∀ δ v, J (σ (α δ) v) = σ δ (J v)) (hsJ : ∀ v, s (Jp v) = J (s v))
    (φp : Rep.res α (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
    (hΦφ : ∀ (F : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) g, (Φ.hom (φp.hom.toLinearMap F) : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U').1 g =
      Jp ((Φ.hom F : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U').1 (Ah g))) (i : ℕ) (x : TwistedPadicCohomology W0 f cc i) :
    eMap Φ (ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq) i
        ((groupCohomology.map α φp i).hom x) =
      (groupCohomology.map α (psiOf σ α Ah J hA hU hJ) i).hom
        (eMap Φ (ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq) i x) := by
  let T := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq
  have hTψ : ∀ F, T.f ((psiOf σp α Ah Jp hA hU hJp).hom F) = (psiOf σ α Ah J hA hU hJ).hom (T.f F) := fun F =>
    Subtype.ext (funext fun g => hsJ _)
  have e1 := groupCohomology_map_fh_comm T α (psiOf σp α Ah Jp hA hU hJp) (psiOf σ α Ah J hA hU hJ) hTψ i (ArtinGaloisProofs.CoefficientComparisonOperators.comparisonOnCohomology Φ i x)
  have e2 := map_sq Φ α φp (psiOf σp α Ah Jp hA hU hJp) (fun F => Subtype.ext (funext (hΦφ F))) i x
  exact (congrArg (ArtinGaloisProofs.CoefficientTransportOperators.fh T i) e2).symm.trans e1.symm

end ArtinGaloisProofs.NebentypusGaloisInvariance
