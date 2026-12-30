import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CuspidalSupports
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.DeepLocalFacts

def DeepRes : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x z : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x z),
  ∀ n : ℕ, n.Prime → Odd n → ∀ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ σ : LocalCorrespondence.Irr x n, ArtinGalois.EllipticPrimeRank.Ell e σ →
  ∀ U : LocalCorrespondence.WD z n, ArtinGalois.SupportRestrictionCharacters.IsResS j (r x n σ) U → ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters U →
  ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (Us : ∀ i, LocalCorrespondence.WD z (d i)) (s : ι → ℂ), LocalCorrespondence.WD.IsSum Us s U →
    ∀ i, 0 < d i → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (Us i)

def LocBddS : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (f : RamanujanSelberg.Form k),
  Tw.Member e t f → ∀ (v : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n), ArtinGalois.Aut.Loc v f.φ σ → ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (r _ f.n σ)

def MemberConductorBound : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k), ∃ C : ℕ, ∀ (e : ℕ) (t : Tw.toTower.Dat)
  (f : RamanujanSelberg.Form k), Tw.Member e t f → ∀ (v : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n), ArtinGalois.Aut.Loc v f.φ σ →
  ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r _ f.n σ) ≤ (if v ∈ Tw.Sd then Tw.N * e else 0) + C

def LocConsR : Prop := DeepRes → LocBddS → MemberConductorBound → ArtinGalois.TopFieldSupport.LocCons
end ArtinGalois.DeepLocalFacts
