import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PartsStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.TwistedEulerPolynomials₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

abbrev ChK (K K' : Fld) : Type := {η : Gal K →* ℂˣ // ∀ g : Gal K, g.1 ∈ Gal K' → η g = 1}

def LocalEulerProductAtRamifiedPlace : Prop := ∀ (B : Base) (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (f : ℕ),
  ArtinGalois.Data.CycExt f K K' → AutomorphicInputs → BaseChangeTowerProperties →
  ∀ (w : RamanujanSelberg.Pl K) (w' : RamanujanSelberg.Pl K'), (B.p : 𝓞 K) ∉ w.asIdeal → PlaceLiesAbove w' w →
  (∀ P, Lies P w → ∀ s ∈ Gal K, ∃ s' ∈ Ine P ⊓ Gal K, s'⁻¹ * s ∈ Gal K') →
  ∀ (n : ℕ), 0 < n → ∀ (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ), IsCuspidalBaseChange₃ φ φ' → ∀ a', SatAt w' φ' a' →
  ∀ P : ChK K K' → (Ql B.p)[X], (∀ η, EulTw B w φ η.1 (P η)) → hp B a' = ∏ᶠ η, P η

def TwistedEulerPolynomialUnique : Prop := ∀ (B : Base) (K : Fld) [NumberField K] (n : ℕ) (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ)
  (η : Gal K →* ℂˣ) (P₁ P₂ : (Ql B.p)[X]), 0 < n → AutomorphicInputs → IsAlmostSphericalCuspForm φ → (B.p : 𝓞 K) ∉ w.asIdeal →
  EulTw B w φ η P₁ → EulTw B w φ η P₂ → P₁ = P₂

def AnchorIsClassical : Prop := ∀ [CanP] (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
  (𝓕 : FamilyThroughAnchor 𝔊 φ0), Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems →
  ∃ x : 𝓕.TT →+* Ql B.p, 𝓕.Appr 𝓕.χ0 x (fun _ => φ0) ∧ 𝓕.LiesOverAnchor x

def UnramifiedEulerPolynomial : Prop := ∀ (B : Base) (K : Fld) [NumberField K] (n : ℕ) (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (a : Multiset ℂ),
  0 < n → AutomorphicInputs → RamanujanSelberg.IsCuspForm φ → SatAt w φ a → EulTw B w φ 1 (hp B a)

def N_join : Prop := LocalEulerProductAtRamifiedPlace → TwistedEulerPolynomialUnique → AnchorIsClassical → UnramifiedEulerPolynomial → ArtinGalois.Fam.FixedComponentDescentParts.PProd
end ArtinGalois.Fam.TwistedEulerPolynomials₂
