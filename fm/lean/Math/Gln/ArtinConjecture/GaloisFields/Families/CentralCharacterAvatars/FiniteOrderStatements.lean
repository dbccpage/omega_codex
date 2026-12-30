import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.LimitStatements
import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.AvatarFiniteOrderLimit
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)

def PAv : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∀ᶠ n in NatHyperfilter₂, ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal D.K, ρ n g ^ m = 1

def ChebotarevFiniteOrderChar : Prop := ∀ (B : Base) (D : Datum B) (ρ : Rep B.p 1) (N : Subgroup AbsGaloisRat), IsOpen (N : Set AbsGaloisRat) →
  N ≤ Gal D.K → (∀ a ∈ Gal D.K, ∀ h ∈ N, a * h * a⁻¹ ∈ N) → DworkFamily.St.IsRep D.K ρ →
  (∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal D.K, ρ g ^ m = 1) → ∀ Z : Set (RamanujanSelberg.Pl D.F), Z.Finite → ∀ g ∈ N,
  ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat), ¬ D.LiesAbovePlaceSet₂ Z w ∧ Lies P w ∧ IsFrob D.K P f ∧ f ∈ N ∧ ρ f = ρ g

def AnchorIsClassicalPoint : Prop := ArtinGalois.Fam.TwistedEulerPolynomials₂.AnchorIsClassical

def N_fin : Prop := PAv → ArtinGalois.Fam.F8c_lim.AvatarsBoundedOrder
def N_cong : Prop := PAv → ArtinGalois.Fam.F8c_lim.AvatarsCongruentOne
end ArtinGalois.Fam.AvatarFiniteOrderLimit
