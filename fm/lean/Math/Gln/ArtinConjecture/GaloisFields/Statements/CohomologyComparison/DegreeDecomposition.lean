import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.AdelicGaloisExtension
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def DegDec : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), SigOfV D lam σ →
  ∀ (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
  (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite),
  Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → ∀ i : ℕ, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ →
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (e : GeneralisedHeckeEigenspace₂ D U σ S A i ≃ₗ[ℂ] M ⊗[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w))),
      ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
        (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Tw : ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w) →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)),
        (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
        IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
          CohomologyEndomorphism₂ D U σ φ i (e.symm y : HcV D U σ i) =
            (e.symm (TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw)) y) :
              HcV D U σ i)

def DegTrN : Prop := DegDec → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → DegTr
end ArtinGalois.Fam
