import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.F12_zero
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

def WeightGaloisActionBijective : Prop := ∀ [CanP], ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' →
  Function.Bijective Y.σ ∧ (∀ x : WeightGroup D', (Y.σ (x, 1)).2 = 1) ∧ ∀ z, Y.L.ν (Y.σ z) = Y.L.ν z

def ConjugateIsFormOfSameLevel : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A' c φ0' → ∀ χ : Arith D', IsOfFinOrder χ.μ →
  ∃ χ' : Arith D', IsOfFinOrder χ'.μ ∧
    (∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2) ∧
    ∀ᶠ n in NatHyperfilter₂, ∀ φ : RamanujanSelberg.G D'.K D'.N → ℂ, IsForm n χ φ → ArtinGalois.Aut.Sph φ → (∀ w, Toral w φ) →
      ∃ φ' : RamanujanSelberg.G D'.K D'.N → ℂ, IsForm n χ' φ' ∧
        ∀ w w' : RamanujanSelberg.Pl D'.K, MvP Y.γ w w' → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ∀ a, HasSatakeParameters₂ w φ' a → HasSatakeParameters₂ w' φ a

def PCoord : Prop := ∀ [CanP], WeightRingProperties → WeightGaloisActionBijective →
  ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ), Seed A c φ0 → Seed A' c φ0' → Y.Spl →
  ∃ (_ : NeZero f) (m : ℕ) (e' : WeightDiamondIwasawaAlgebra D' c ≃ₐ[c.O] ArtinGalois.FA.B0 c.O m f) (e : WeightDiamondIwasawaAlgebra D c ≃ₐ[c.O] MvPowerSeries (Fin m) c.O),
    (∀ s, e' (Y.sS c s) = ArtinGalois.FA.cyclicVariableShift c.O m f (e' s)) ∧ ∀ s, e (Y.L.sm c s) = ArtinGalois.FA.diag c.O m f (e' s)

def N_join : Prop := WeightGaloisActionBijective → ConjugateIsFormOfSameLevel → PCoord → N_F12_0
end ArtinGalois.Fam.F12_zero
