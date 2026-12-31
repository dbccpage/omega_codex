import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def SigOf (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) : Prop :=
  ∃ (W : LowestWeightDataChoice D lam) (e : V ≃+ AmbientWeightTensorSpace W), (∀ (z : ℂ) v, e (z • v) = B.iC.symm z • e v) ∧ ∀ γ v, e (σ γ v) = weylModuleRationalRepresentation D W γ (e v)
def IsFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) : Prop :=
  ∀ a b, (h.val a b).1 = (if a = b then 1 else 0) ∧ (h.val a b).2 = u.val a b
def IsLocalHeckeOperator {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) (t : GL (Fin n) x.K)
    (T : Fix σ Uw →ₗ[ℂ] Fix σ Uw) : Prop :=
  ∀ v : Fix σ Uw, ((T v : Fix σ Uw) : σ.V) = ∑ᶠ h ∈ MulAction.orbit Uw (t : GL (Fin n) x.K ⧸ Uw), σ.π (Quotient.out h) v
def P2e : Prop := ∀ (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V),
  SigOf D lam σ → ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite),
  Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) →
  ((HasWt lam (hn ▸ f.φ) → (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) →
      GeneralisedHeckeEigenspace₂ D U σ S A D.β ≠ ⊥) ∧
    ((∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → HasWt lam (hn ▸ f.φ)) ∧
    ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) → HasWt lam (hn ▸ f.φ) →
      ∃ e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)),
        ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
          (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
          (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
          IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
            CohomologyEndomorphism₂ D U σ φ D.β (e.symm y : HcV D U σ D.β) =
              (e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV D U σ D.β))
def GenIn : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n),
  RamanujanSelberg.IsCuspForm φ → Loc w φ σ → σ.Generic
def FlathDimensionFormula : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ)
  (Uw : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (w.adicCompletion K))) (σw : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) n),
  RamanujanSelberg.IsCuspForm φ → Sph φ → (∀ w, Loc w φ (σw w)) → (∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w n) →
  (∀ᶠ w in cofinite, Module.finrank ℂ (Fix (σw w) (Uw w)) = 1) ∧ ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w))
end ArtinGalois.CuspidalCohomologyInputs
