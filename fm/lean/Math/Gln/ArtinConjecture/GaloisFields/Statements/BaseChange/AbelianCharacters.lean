import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AbelianExtensionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
def StepChars : Prop := AllExt fun F K _ _ _ _ _ => IsAbelianGalois F K →
  ∃ (u : RamanujanSelberg.Form K) (α : Fin (Module.finrank F K) → RamanujanSelberg.Form F), u.n = 1 ∧ Sph u.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum u) 1 ∧
    (∀ j, InducedDatumApproximation.FinChar (α j) ∧ EqAtAlmostAllPlaces (res K (cuspFormDatum (α j))) 1) ∧ (∀ i j, Pair.Near (α i) (α j) → i = j) ∧
    ExI u ⟨_, α, fun _ => 0⟩
def Conj : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsGalois F K →
  ∀ (v : RamanujanSelberg.Pl F) (w w' : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)) (e' : LocalCorrespondence.Ext (lf v) (lf w')), e.Over → e'.Over →
  ∀ (m : ℕ) (Z : WD (lf v) m) (Y : WD (lf w) m) (Y' : WD (lf w') m), WD.IsRes e Z Y → WD.IsRes e' Z Y' →
  (∀ (n : ℕ) (V : WD (lf v) n) (T : WD (lf w) n) (T' : WD (lf w') n), WD.IsRes e V T → WD.IsRes e' V T' → EL.hom T Y = EL.hom T' Y') ∧
  ∀ (A' : RamanujanSelberg.RealIsobaricSum K) (a : Dat F) (X : Fam K), IsSum A' → EqAtAlmostAllPlaces (isobaricSumDatum A') (res K a) → OfSum r A' X →
    EL.hom (X.fin w) Y = EL.hom (X.fin w') Y'
def NStepChars : Prop := Main → Base → Ops → ArtinFamilyInduction.ArtinInductionCompatibility → FamilyRanksAndTraces.Ranks → EL.WDa → StepChars
def GaloisInvarianceReduction : Prop := Main → Base → Ops → InducedFamilyCharacter.IndTr → FamilyRanksAndTraces.Ranks → EL.WDa → Conj
end ArtinGalois.AbelianExtensionCharacters
