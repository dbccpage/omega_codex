import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed CanP)
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (Reached IsBase IsBaseChangeFamily)
open ArtinGalois.ZX (AllSl InvolK Invol)
open scoped Classical
noncomputable section
namespace ArtinGalois.SliceCharactersToralPlaces
def CentralCharacterModSmallIdeal : Prop := AllSl fun J _ _ A _ _ 𝓕 _ _ _ _ => ∀ ζ, 𝓕.IsCen ζ → ∀ (s : AbsGaloisRat) (h : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK _),
  h.1 = ArtinSoluble.ofAbsGaloisRat J.p s → 𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ J.b)
def CenEx : Prop := AllSl fun J D _ A _ _ 𝓕 _ _ _ _ => ∀ χ x Fs, 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter, ∃ ρ, ArtinGalois.Fam.IsCentralCharacterAvatar J (Fs n) ρ) ∧
  ∀ R : Reached D A, ∀ᶠ n in NatHyperfilter, letI := R.inst n; ∀ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' →
    ∃ ρ, ArtinGalois.Fam.IsCentralCharacterAvatar J φ' ρ
def TamePlacesToral : Prop := AllSl fun J D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  (∀ w ∈ X.S₀, w ∉ pPlaces J.p → X.Toral w) ∧
  ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ w ∈ Y.S₀, w ∉ pPlaces J.p → Y.Toral w
def TamePlacesToralOfBaseChange : Prop := ∀ [CanP], ArtinGalois.Fam.BlockPolynomialsStatement → ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZX.BaseChangeApproximantConvergence → ArtinGalois.ZX.ApproximantBaseChangeIsForm → TamePlacesToral
def PolarN : Prop := ∀ [CanP], ArtinGalois.Fam.CentralCharacterStatement → ArtinGalois.Fam.FamilyPolarisationStatement → ArtinGalois.ZX.BaseChangeApproximantConvergence → ArtinGalois.ZX.ApproximantBaseChangeIsForm → CentralCharacterModSmallIdeal → CenEx → TamePlacesToral →
  ArtinGalois.ZX.PolarC
end ArtinGalois.SliceCharactersToralPlaces
