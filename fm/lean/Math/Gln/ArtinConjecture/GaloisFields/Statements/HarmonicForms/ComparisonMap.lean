import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def RepresentsByHorizontalForm {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (i : ℕ) (cl : Om D j ρi U i → HcV D U σ i)
    (x : HcV D U σ i) (ω : Om D j ρi U i) : Prop :=
  (∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω) ∧ d i ω = 0 ∧
    (∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → (ω : Alt D V i) X = 0) ∧
    AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw i ω) ∧ cl ω = x
def HarmonicComparisonMap {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (i : ℕ) (cl : Om D j ρi U i → HcV D U σ i)
    (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (x : HcV D U σ i) : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i :=
  clR (TfQ M ι ev Yf tw i ((Classical.epsilon (RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x) : Om D j ρi U i) : Alt D V i))
def FormTransportPremises {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M) : Prop :=
  HqH D j wt σ ρi U Uw S f A ∧ f.n = D.N ∧ (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) ∧ IsStandardIdentification j M ι ∧
    IsCoefficientIntertwiner j M ρi ι ev ∧ IsBasisVectorTransport j M ι Yf ∧ IsRealPowerOfAbsDet M tw ∧
    (∀ d' : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d' →
      ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d' k ω) = AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω)) ∧
    AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr
def HqP {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (i : ℕ)
    (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (cl : Om D j ρi U i → HcV D U σ i) : Prop :=
  FormTransportPremises D j wt σ ρi U Uw S f A M ι ev Yf tw hr ∧ AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i clR ∧ IsChevalleyEilenbergOnForms D j ρi U d ∧ ClF D j σ ρi U d i cl
def CentralInvariantRepresentative : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl, HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  ∀ x, ∃ ω, RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x ω
def ClassTransportWellDefined : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl, HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  ∀ x ω ω', RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x ω → RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x ω' →
    clR (TfQ M ι ev Yf tw i ω) = clR (TfQ M ι ev Yf tw i ω')
def ClassTransportInjective : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl, HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  Function.Injective (HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR)
def ClassTransportAdditive : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl, HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  ∀ (c : ℂ) x x', HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR (c • x + x') =
    algebraMap ℂ M.T c • HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR x + HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR x'
def ClassTransportGenEigenspace : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl, HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  ∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR x ∈ ArtinGalois.HarmonicCochainModel.X2 M i
def ClassTransportKunneth : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (hn : f.n = D.N) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i clR hr d cl,
  HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl →
  ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, (∃ x, HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR x = clR (hr y)) →
    ∃ ω : Om D j ρi U i, (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i ∧ TfQ M ι ev Yf tw i ω = hr y
def HarmonicRepIsForm : Prop := ∀ {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M),
  AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr → ∀ y ∈ (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
    ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (M.u.M.π k.1 - ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) • LinearMap.id),
    AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (hr y)
def ClassSquareOfHarmonic : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → ClassTransportInjective → ClassTransportAdditive → ClassTransportGenEigenspace → ClassTransportKunneth → CochainIffHarmonic → HarmonicRepIsForm → HarmCl → HarmInv → ClassSquareEigenKunneth
def HarmonicOfCochain : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (hn : f.n = D.N) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i hr,
  FormTransportPremises D j wt σ ρi U Uw S f A M ι ev Yf tw hr →
  ∀ ω : Om D j ρi U i, (ω : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i → ∃ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, TfQ M ι ev Yf tw i ω = hr y
def CochainOfHarmonic : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (hn : f.n = D.N) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw i hr,
  FormTransportPremises D j wt σ ρi U Uw S f A M ι ev Yf tw hr →
  ∀ ω : Om D j ρi U i, ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, TfQ M ι ev Yf tw i ω = hr y → (ω : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i
def CochainIffHarmonicOfParts : Prop := HarmonicOfCochain → CochainOfHarmonic → CochainIffHarmonic
end ArtinGalois.HarmonicFormComparison
