import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

def IsHeckeCompatibleFactorisation {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w))) : Prop :=
  ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
    (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
    IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
      CohomologyEndomorphism₂ D U σ φ D.β (e.symm y : HcV D U σ D.β) =
        (e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV D U σ D.β)

def Core : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite),
  Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  (∀ i < D.β, GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥) ∧
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)), IsHeckeCompatibleFactorisation D σ U Uw S hS A σw e

def OccurrenceInDegreeBeta : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V),
  SigOfV D lam σ → ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N),
  Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → HasWt lam (hn ▸ f.φ) →
  (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) → GeneralisedHeckeEigenspace₂ D U σ S A D.β ≠ ⊥

def WtConv : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V),
  SigOfV D lam σ → ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N),
  Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → HasWt lam (hn ▸ f.φ)

def FixVec : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
  (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N), Lev D U Uw S → Sph f.φ → (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
  (∀ w, Fix (σw w) (Uw w) ≠ ⊥) →
  ∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g

def SphLine : Prop := ∀ {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (w : RamanujanSelberg.Pl D.K) (a : Multiset ℂ)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N), Sph f.φ → RamanujanSelberg.Sat w f.φ a → Loc w (hn ▸ f.φ) σ →
  Module.finrank ℂ (Fix σ (RamanujanSelberg.KO w D.N)) = 1

def LocIrr : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)),
  IsOpen (Uw : Set (GL (Fin n) x.K)) → IsCompact (Uw : Set (GL (Fin n) x.K)) →
  ∀ W : Submodule ℂ (Fix σ Uw), (∀ t Tw, IsLocalHeckeOperator σ Uw t Tw → ∀ y ∈ W, Tw y ∈ W) → W = ⊥ ∨ W = ⊤

def LocalHeckeOperatorExists : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)),
  IsOpen (Uw : Set (GL (Fin n) x.K)) → IsCompact (Uw : Set (GL (Fin n) x.K)) → ∀ t, ∃ Tw, IsLocalHeckeOperator σ Uw t Tw

def GlobalHeckeOperatorExists : Prop := ∀ {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) U Uw S, Lev D U Uw S → ∀ t, ∃ φ, IsDoubleCosetHeckeOperator₃ D U σ t φ

end ArtinGalois.CuspidalOccurrence
