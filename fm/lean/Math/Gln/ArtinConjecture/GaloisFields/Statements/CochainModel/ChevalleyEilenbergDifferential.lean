import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def DRd : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∃ d : ∀ n, Rep.of (DifferentialFormsRep D j ρi U n) ⟶ Rep.of (DifferentialFormsRep D j ρi U (n + 1)),
    IsChevalleyEilenbergOnForms D j ρi U (fun n v => (d n).hom v)
def DeRhamSqZero : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d → ∀ n v, d (n + 1) (d n v) = 0
def DeRhamAugmentation : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∃ aug : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DifferentialFormsRep D j ρi U 0),
    IsAug D j ρi U (fun f => ((aug.hom f : Om D j ρi U 0) : Alt D V 0)) ∧ Function.Injective aug.hom ∧
    ∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d → ∀ v, d 0 v = 0 ↔ v ∈ Set.range aug.hom
def DeRhamPoincareLemma : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d →
    ∀ n v, d (n + 1) v = 0 → v ∈ Set.range (d n)
def DeRhamFormsAcyclic : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∀ n, LocallySymmetricDeRham.Acyc (Rep.of (DifferentialFormsRep D j ρi U n) : Rep ℂ (GL (Fin D.N) D.K))
def SmoothCutoffExists : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) U Uw S, Lev D U Uw S →
  ∃ χ : RamanujanSelberg.G D.K D.N → ℝ, IsSmoothAtInfinity₂ D j (fun x => (χ x : ℂ)) ∧
    (∀ u ∈ U, ∀ h x, IsFinPartA D u h → χ (x * h) = χ x) ∧
    (∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, χ (x * h) = χ x) ∧
    (∀ x (Y₀ : RealLieAlgebraCoordinates D j), ∃ s : Finset (GL (Fin D.N) D.K),
      ∀ᶠ Y in nhds Y₀, ∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0) ∧
    ∀ x, ∃ s : Finset (GL (Fin D.N) D.K), (∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) ∧
      ∑ γ ∈ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 1
def FormsAcyclicOfCutoff : Prop := SmoothCutoffExists → DeRhamFormsAcyclic
def DeRhamResolutionOfExactAcyclic : Prop := DRd → DeRhamSqZero → DeRhamAugmentation → DeRhamPoincareLemma → DeRhamFormsAcyclic → DeRhamResolution
end ArtinGalois.HarmonicFormComparison
