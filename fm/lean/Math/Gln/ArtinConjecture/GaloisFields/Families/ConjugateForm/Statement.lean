import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GaloisActionStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.ConjugateForm
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb AbsGaloisRat Gal)

def IsConjugateToralFormPair [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (n : ℕ)
    (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ) : Prop :=
  IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) ∧ IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ (∀ w, Toral w φ) ∧ IsAlmostSphericalCuspForm φ' ∧ IsGaloisConjugateForm Y.γ⁻¹ φ φ' ∧
  (∃ s : D'.K ≃+* D'.K, ∀ x : D'.K, ((s x : D'.K) : Qb) = Y.γ⁻¹ (x : Qb)) ∧
  (∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2) ∧
  (∀ τ, χ'.m τ = 0) ∧ IsOfFinOrder χ'.μ

def ConjugateFormOrdinary₂ : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → F12_zero.WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' → ∀ᶠ n in NatHyperfilter₂, ∀ (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsConjugateToralFormPair Y n χ χ' φ φ' → ∀ (v : D'.P) (w : RamanujanSelberg.Pl D'.K), PlaceLiesAbove w v.1 → Ord (lamOf χ') v.1 (χ'.χ v) w φ'

def ConjugateFormBlocks₂ : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → F12_zero.WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' → ∀ᶠ n in NatHyperfilter₂, ∀ (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsConjugateToralFormPair Y n χ χ' φ φ' → χ'.Lev n → ∀ (i : Fin D'.r) (w : RamanujanSelberg.Pl D'.K), n ≠ 0 → PlaceLiesAbove w (D'.q i n) → Blk χ' i n w φ'

def ConjugateFormLevel₂ : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → F12_zero.WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' → ∀ᶠ n in NatHyperfilter₂, ∀ (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsConjugateToralFormPair Y n χ χ' φ φ' → (∀ w, Toral w φ') ∧ HasLevelFixedVector D' φ'

def ConjugateFormSatake : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → F12_zero.WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' → ∀ᶠ n in NatHyperfilter₂, ∀ (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsConjugateToralFormPair Y n χ χ' φ φ' → (∀ w, ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ArtinGalois.Aut.Unr w φ') ∧
      ∀ w w' : RamanujanSelberg.Pl D'.K, MvP Y.γ w w' → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ∀ a, HasSatakeParameters₂ w φ' a → HasSatakeParameters₂ w' φ a

def FiniteOrderArithmeticWeightZero : Prop := ∀ (B : Base) (D : Datum B) (χ : Arith D), IsOfFinOrder χ.μ → ∀ τ, χ.m τ = 0
def N_join : Prop := ConjugateFormOrdinary₂ → ConjugateFormBlocks₂ → ConjugateFormLevel₂ → ConjugateFormSatake → ArtinGalois.Fam.F12_zero.ConjugateIsFormOfSameLevel
end ArtinGalois.Fam.ConjugateForm
