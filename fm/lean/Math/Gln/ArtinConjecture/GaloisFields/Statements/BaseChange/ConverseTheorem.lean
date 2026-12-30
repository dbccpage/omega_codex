import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CentralCharacterArchimedeanData
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.ConverseTheoremRankAtLeastTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
def ConverseTheoremRankGeTwo : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (n : ℕ) (S : Finset (RamanujanSelberg.Pl F)), 2 ≤ n → S.Nonempty →
  ∃ V : ∀ v : RamanujanSelberg.Pl F, WD (lf v) n, (∀ v ∈ S, (V v).Irr) ∧ ∀ (φ : Fam F) (a : Dat F), φ.n = n + 1 → Small φ → HasAutomorphicDeterminant r φ →
    HasDat φ a → (∀ (σ : RamanujanSelberg.Form F) (ψ η : Fam F), σ.n = n → OfForm r σ ψ → (∀ v ∈ S, UTw (V v) (ψ.fin v)) → IsTensorFamily₃ φ ψ η →
      Nice ε η ∧ ∀ v ∈ S, (η.fin v).inv = ⊥) →
    ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces a (isobaricSumDatum T)
def ConverseRankGeTwoReduction : Prop := ConverseCentralCharacter.CentralCharacterArchimedeanData → ConverseCentralCharacter.TwistedFunctionalEquationModelForm → ConverseCentralCharacter.Back → LocalGlobalInputs.Lent2 → DeligneLocalConstants.Loc → AutomorphicParameterComparison.Lent → AutomorphicParameterComparison.FamilyOperationsComparison → Main → Ops → ConverseTheoremRankGeTwo
def GaloisBaseChangeOfConverseGeTwo : Prop := EL.WDb → EL.WDc → DeligneLocalConstants.Loc → Main → Base → Ops → FunSum → ConverseTheoremRankGeTwo → RamanujanRealPlaceRational → L1c → CondInd2 → LocalTwistFactorExchange → WeakInductionBaseChangeTransfer → InducibleGaloisBaseChange
end ArtinGalois.ConverseTheoremRankAtLeastTwo
