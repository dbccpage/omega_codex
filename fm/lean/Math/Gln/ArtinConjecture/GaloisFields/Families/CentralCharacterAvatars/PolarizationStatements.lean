import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.F8_pol
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

def PolSat {K : Fld} [NumberField K] {n : ℕ} (g : AbsGaloisRat) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ (P : Ideal Zb) (w' : RamanujanSelberg.Pl K) a, Lies P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a →
    RamanujanSelberg.Sat w' φ (a.map (·⁻¹))

def CenConj : Prop := ∀ (B : Base) (K : Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (g : AbsGaloisRat),
  AutomorphicInputs → 0 < n → IsAlmostSphericalCuspForm φ → (∀ x ∈ K, g x ∈ K) → PolSat g φ →
  ∀ ρ, IsCentralCharacterAvatar B φ ρ → ∀ x ∈ Gal K, ρ (g * x * g⁻¹) * ρ x = 1

def CentralAvatarBaseChange : Prop := ∀ (B : Base) (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (n : ℕ)
  (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ), AutomorphicInputs → BaseChangeTowerProperties → 0 < n → Reach K K' → IsCuspidalBaseChange₃ φ φ' →
  ∀ ρ ρ', IsCentralCharacterAvatar B φ ρ → IsCentralCharacterAvatar B φ' ρ' → ∀ x ∈ Gal K', ρ' x = ρ x

def N_join : Prop := CenConj → CentralAvatarBaseChange → PolarizationImplication
end ArtinGalois.Fam.F8_pol
