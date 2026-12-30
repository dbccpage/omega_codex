import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyRingLevelEuler

def FamilyHeckeRingLocalNoetherian : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun J _ _ _ _ _ 𝓕 _ =>
  ∃ _ : IsLocalRing 𝓕.HeckeRingScalarExtension, IsNoetherianRing 𝓕.HeckeRingScalarExtension ∧ IsAdicComplete (IsLocalRing.maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension ∧
    {y | 𝓕.ClW y}.Countable ∧ (∀ a, (∀ y, 𝓕.ClW y → y a = 0) → a = 0) ∧
    (∀ y, 𝓕.ClW y → ∀ a, ¬ IsUnit a → ‖y a‖ < 1) ∧
    (∀ c : ℕ → WittSubring J.p, ∃ b, ∀ y, 𝓕.ClW y → HasLim (fun m => (c m : ℂ_[J.p])) (y b)) ∧
    ∀ a, ∃ (c : ℕ → WittSubring J.p) (b : 𝓕.HeckeRingScalarExtension), (∀ y, 𝓕.ClW y → HasLim (fun m => (c m : ℂ_[J.p])) (y b)) ∧ ¬ IsUnit (a - b)

def PComplete : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun _ _ _ _ _ _ 𝓕 _ =>
  ∃ _ : IsLocalRing 𝓕.HeckeRingScalarExtension, IsAdicComplete (IsLocalRing.maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension

def PCount : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun _ _ _ _ _ _ 𝓕 _ => {y | 𝓕.ClW y}.Countable

def ClassicalPointsContinuous : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun _ _ _ _ _ _ 𝓕 _ =>
  ∀ y, 𝓕.ClW y → ∀ a : 𝓕.HeckeRingScalarExtension, ¬ IsUnit a → ‖y a‖ < 1

def PResidue : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun J _ _ _ _ _ 𝓕 _ =>
  ∀ a, ∃ (c : ℕ → WittSubring J.p) (b : 𝓕.HeckeRingScalarExtension), (∀ y, 𝓕.ClW y → HasLim (fun m => (c m : ℂ_[J.p])) (y b)) ∧ ¬ IsUnit (a - b)

def PLevel : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.AllFake fun J _ D _ _ _ 𝓕 L =>
  ∃ (S₀ : Set (Place J.p)) (H : Place J.p → Polynomial 𝓕.HeckeRingScalarExtension), IsLevel L S₀ ∧ (∀ w, ∀ g ∈ L, H (g • w) = H w) ∧
    ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
      (Place.ofSeq J.p v ∉ S₀ ↔ ArtinGalois.Fam.Off D w) ∧ (ArtinGalois.Fam.Off D w → H (Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map 𝓕.toW)

def PForms : Prop := ArtinGalois.ZZ.FIn → ArtinGalois.ZZ.LocWell → ArtinGalois.ZZ.AvatarLocalAgreement → ArtinGalois.ZZ.AllFake fun J B D _ _ _ 𝓕 _ =>
  ∃ π : (𝓕.HeckeRingScalarExtension →+* Ultra ℂ_[J.p]) → ℕ → Form,
    (∀ y, 𝓕.ClW y → ∃ χ x Fs, 𝓕.Ext x y ∧ 𝓕.Appr χ x Fs ∧ ∀ᶠ m in NatHyperfilter, ArtinGalois.ZZ.IsOf (π y m) (Fs m)) ∧
    (∀ y, 𝓕.ClW y → ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
      ArtinGalois.Fam.Off D w → ∀ᶠ m in NatHyperfilter, (π y m).Unr (v m)) ∧
    (∀ y, 𝓕.ClW y → ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
      ArtinGalois.Fam.Off D w → ∀ i, HasLim (fun m => ((π y m).H B.ι (v m)).coeff i) (y (((𝓕.FamilyHeckePolynomial w).map 𝓕.toW).coeff i))) ∧
    ∀ y χ x φ, 𝓕.Cl χ x → 𝓕.Ext x y → ArtinGalois.Fam.IsOldFormLimitPoint χ (x.comp 𝓕.πT) φ →
      ∃ π' : Form, ArtinGalois.ZZ.IsOf π' φ ∧ ∀ᶠ m in NatHyperfilter, π'.IsConj 1 (π y m)

end ArtinGalois.FamilyRingLevelEuler
