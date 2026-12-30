import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def WeightModelExistsIntegralLevel : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → HqH D j wt σ ρi U Uw S f A → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) →
  ∃ M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A, ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)
def HarmonicComparisonIntegralLevel : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (Tf : ∀ k, Alt D V k →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M),
    (∀ k (ω : Om D j ρi U k), Tf k ω = 0 → ω = 0) ∧
    (∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d →
      ∀ k (ω : Om D j ρi U k), Tf (k + 1) (d k ω) = AutomorphicCohomology.dExt M.u.w (Tf k ω)) ∧
    ∀ i (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M),
      AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i clR → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
      (∀ ω : Om D j ρi U i, (ω : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i ↔ ∃ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, Tf i ω = hr y) ∧
      ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
      ∀ cl : Om D j ρi U i → HcV D U σ i, ClF D j σ ρi U d i cl →
      ∃ E' : HcV D U σ i →+ AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i,
        Function.Injective E' ∧ (∀ (c : ℂ) x, E' (c • x) = algebraMap ℂ M.T c • E' x) ∧
        (∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ E' x ∈ ArtinGalois.HarmonicCochainModel.X2 M i) ∧
        (∀ ω : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω) → d i ω = 0 →
          (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i → E' (cl ω) = clR (Tf i ω)) ∧
        ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, (∃ x, E' x = clR (hr y)) →
          ∃ ω : Om D j ρi U i, (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i ∧ Tf i ω = hr y
def HarmonicComparisonIntegralLevelOfParts : Prop := WeightModelExistsIntegralLevel → StandardIdentificationExists → CoefficientIsoExists → BasisVectorTransportExists → DetTwistChainMap → FormTransportInjective → CochainIffHarmonic → ClassSquareEigenKunneth → HarmonicComparisonIntegralLevel
def HarmClK : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
  ∀ i, (i = D.β ∨ i = D.β + 1) →
    ∀ ω (h : ω ∈ Om D j ρi U i), ω ∈ Coch D j ρi U (hn ▸ f.φ) i → d i ⟨ω, h⟩ = 0
def HarmInjK : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) → Sph f.φ → UnitaryTraceFormula.RegAlg f →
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
def HarmImK : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) → Sph f.φ → UnitaryTraceFormula.RegAlg f →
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
def HarmClKOf : Prop := HarmonicComparisonIntegralLevel → ArtinGalois.HarmonicCochainModel.C2a → HarmClK
def HarmInjKOf : Prop := HarmonicComparisonIntegralLevel → ArtinGalois.HarmonicCochainModel.C2a → HarmClK → HarmInv → HarmInjK
def HarmImKOf : Prop := HarmonicComparisonIntegralLevel → ArtinGalois.HarmonicCochainModel.C2a → ArtinGalois.HarmonicCochainModel.C2b → HarmClK → HarmInv → HarmImK
def HarmClRed : Prop := HarmClK → HarmCl
def HarmInjRed : Prop := HarmInjK → HarmInj
def HarmImRed : Prop := HarmImK → HarmIm
end ArtinGalois.HarmonicFormComparison
