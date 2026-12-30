import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def HarmonicProjectionSmooth : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ i, (i = D.β ∨ i = D.β + 1) → Coch D j ρi U (hn ▸ f.φ) i ≤ Om D j ρi U i
def HarmCl : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
  ∀ i, (i = D.β ∨ i = D.β + 1) →
    ∀ ω (h : ω ∈ Om D j ρi U i), ω ∈ Coch D j ρi U (hn ▸ f.φ) i → d i ⟨ω, h⟩ = 0
def HarmInv : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : ℕ)
  (ω : Alt D V i) (h : ω ∈ Om D j ρi U i), ω ∈ Coch D j ρi U φ i → ∀ γ, DifferentialFormsRep D j ρi U i γ ⟨ω, h⟩ = ⟨ω, h⟩
def HarmInj : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
  ∀ i, (i = D.β ∨ i = D.β + 1) →
    ∀ cl : Om D j ρi U i → HcV D U σ i,
      (∀ x, ∃ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) ∧ d i v = 0 ∧ cl v = x) →
      (∀ v v' (t : ℂ), (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (∀ γ, DifferentialFormsRep D j ρi U i γ v' = v') →
        d i v' = 0 → cl (t • v + v') = t • cl v + cl v') →
      (∀ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (cl v = 0 ↔ ∃ (k : ℕ) (u : Om D j ρi U k) (hk : k + 1 = i),
        (∀ γ, DifferentialFormsRep D j ρi U k γ u = u) ∧ (hk ▸ d k u : Om D j ρi U i) = v)) →
      (∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
        ∀ v v' : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → IsHeckeImageCochain D U t (v : Alt D V i) (v' : Alt D V i) →
          cl v' = CohomologyEndomorphism₂ D U σ φ' i (cl v)) →
      Set.InjOn (fun ω : Om D j ρi U i => cl ω) {ω | (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i}
def HarmIm : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
  ∀ i, (i = D.β ∨ i = D.β + 1) →
    ∀ cl : Om D j ρi U i → HcV D U σ i,
      (∀ x, ∃ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) ∧ d i v = 0 ∧ cl v = x) →
      (∀ v v' (t : ℂ), (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (∀ γ, DifferentialFormsRep D j ρi U i γ v' = v') →
        d i v' = 0 → cl (t • v + v') = t • cl v + cl v') →
      (∀ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (cl v = 0 ↔ ∃ (k : ℕ) (u : Om D j ρi U k) (hk : k + 1 = i),
        (∀ γ, DifferentialFormsRep D j ρi U k γ u = u) ∧ (hk ▸ d k u : Om D j ρi U i) = v)) →
      (∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
        ∀ v v' : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → IsHeckeImageCochain D U t (v : Alt D V i) (v' : Alt D V i) →
          cl v' = CohomologyEndomorphism₂ D U σ φ' i (cl v)) →
      (fun ω : Om D j ρi U i => cl ω) '' {ω | (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i} =
        (GeneralisedHeckeEigenspace₂ D U σ S A i : Set (HcV D U σ i))
def HarmPOf : Prop := HarmonicProjectionSmooth → HarmCl → HarmInv → HarmInj → HarmIm → HarmonicCochainsAreClosedForms
end ArtinGalois.HarmonicFormComparison
