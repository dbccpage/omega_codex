import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactReciprocity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.PolesConductorsRootNumbers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicParameterComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)
structure Lent : Prop where
  fn : AutomorphicRepresentation.Functoriality
  ck : AutomorphicRepresentation.AllChecks
  ck3 : AutomorphicRepresentation.TemperednessAndRigidity
  xh : CompletedLFunctionResults.Main
  h4 : CompletedLFunctionResults.PoleOrdersRootNumbersArtin
  sat : WeilDeligneDictionary.Checks
  bcC : CyclicBaseChange.CyclicBaseChangeTotallyComplex
  bcA : SolubleTowers.BaseChange
def FinitePlaceComparison : Prop := AllF fun F _ _ => ∀ f : RamanujanSelberg.Form F, Sph f.φ → (∃ π, RepOf f π) ∧
  ∀ π, RepOf f π → ∀ v (σ : LocalCorrespondence.Irr (lf v) f.n), Loc v f.φ σ ↔ π.Loc v σ.π
def FamilyExistenceComparison : Prop := AllF fun F _ _ => (∀ φ : Fam F, ∃ ψ, IsSameParameterFamily φ ψ) ∧
  (∀ (n : ℕ) (ψ : AutomorphicRepresentation.Fam F n), (∀ᶠ v in cofinite, (ψ.fin v).Unr) → (∀ τ, ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (ψ.inf τ) b l u) →
    (∀ τ P, HasComplexParameter₂ (ψ.inf τ) P → HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2))) →
    (∀ τ, ComplexEmbedding.IsReal τ → ∃ P, HasRealParameter₂ (ψ.inf τ) P) → ∃ (φ : Fam F) (h : n = φ.n), IsSameParameterFamily φ (h ▸ ψ)) ∧
  (∀ (φ φ' : Fam F) (h : φ.n = φ'.n) (ψ ψ' : AutomorphicRepresentation.Fam F φ.n), IsSameParameterFamily φ ψ → IsSameParameterFamily φ' (h ▸ ψ') →
    (IsLocallyIsomorphicFamily φ φ' ↔ ψ.Iso ψ') ∧ (Dual φ φ' ↔ CompletedLFunctionResults.IsDualParameterFamily ψ ψ')) ∧
  ∀ (φ φ' η : Fam F) ψ ψ', IsSameParameterFamily φ ψ → IsSameParameterFamily φ' ψ' → IsTensorFamily₃ φ φ' η →
    ∃ (h : φ.n * φ'.n = η.n) (χ : AutomorphicRepresentation.Fam F (φ.n * φ'.n)), ψ.IsTensorFamily ψ' χ ∧ IsSameParameterFamily η (h ▸ χ)
def LEpsilonFactorComparison : Prop := AllL fun _ ε _ => AllF fun F _ _ => ∀ (φ : Fam F) ψ, IsSameParameterFamily φ ψ →
  (CompletedLFunctionResults.Nice ε ψ 0 → Nice ε φ) ∧ ((∃ T, CompletedLFunctionResults.Weak ε ψ T) → FamilySelfFunctionalEquation ε φ)
def InductionRestrictionComparison : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (φ' : Fam K) (φ : Fam F) ψ' ψ, IsSameParameterFamily φ' ψ' → IsSameParameterFamily φ ψ → (Ind φ' φ ↔ ψ'.Ind ψ)) ∧
  ∀ (φ : Fam F) (φ' : Fam K) (h : φ.n = φ'.n) ψ (ψ' : AutomorphicRepresentation.Fam K φ.n), IsSameParameterFamily φ ψ → IsSameParameterFamily φ' (h ▸ ψ') → (Res φ φ' ↔ ψ.Res ψ')
def FamilyOperationsComparison : Prop := FamilyExistenceComparison ∧ LEpsilonFactorComparison ∧ InductionRestrictionComparison
def Strip : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') φ φ' χ,
  π.Cuspidal → π'.Cuspidal → π.Unitary → π'.Unitary → π.Rec r φ → π'.Rec r φ' → φ.IsTensorFamily φ' χ →
  (∀ t, ¬ CompletedLFunctionResults.Contra π π' t) → CompletedLFunctionResults.Nice ε χ 0
def StrongArtinTransfer : Prop := AllL fun _ _ r => ∀ (F : Type) [Field F] [NumberField F] (k : DworkFamily.St.Fld) [NumberField k] (_ : F ≃+* k) (d : ℕ),
  StrongArtinUpToDimension k d → AutomorphicRepresentation.StrongArtin F r fun N _ => N ≤ d
def InductionBaseChangeTransfer : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => ∀ P : ℕ → Prop,
  ((∀ f : RamanujanSelberg.Form K, Sph f.φ → P f.n → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S) → TopX.InductionOfAllowedRank r P F K) ∧
  ((∀ f : RamanujanSelberg.Form F, Sph f.φ → P f.n → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S) → TopX.BaseChangeOfCuspidalOfRank r P F K)
end ArtinGalois.AutomorphicParameterComparison
