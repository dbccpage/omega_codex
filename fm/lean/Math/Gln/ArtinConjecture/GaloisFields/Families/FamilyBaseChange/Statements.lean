import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGalois.Fam.F9_one
open ArtinGalois.Fam

def AnchorBaseChangeIsAnchor : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → BaseChangeTowerProperties → ToralBaseChangeIsForm →
  ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D') (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ),
    ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D.IsGal → D'.SatisfiesStandingConditions → D'.IsGal → Anchor χ0 φ0 →
    ∀ φ0' : RamanujanSelberg.G D'.K D'.N → ℂ, IsCuspidalBaseChange₃ φ0 φ0' → HasLevelFixedVector D' φ0' → (∀ w, ¬ D'.LiesAbovePlaceSet₂ D'.S0 w → ArtinGalois.Aut.Unr w φ0') →
      NonAb B φ0' → ∃ χ : Arith D', (∀ g : WeightGroup D', χ.μ g = χ0.μ (L.ν (g, 1)).1) ∧ Anchor χ φ0'

def ExistsBaseChangeFamily : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → HeckeBaseChangeHom →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D'.SatisfiesStandingConditions → D'.IsGal →
    ∀ (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ) (χ' : Arith D'), IsCuspidalBaseChange₃ φ0 φ0' → HasLevelFixedVector D' φ0' →
      (∀ w, ¬ D'.LiesAbovePlaceSet₂ D'.S0 w → ArtinGalois.Aut.Unr w φ0') → Anchor χ' φ0' →
      (∀ g : WeightGroup D', χ'.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) →
      ∀ 𝔊' : Loci D' c, Canon 𝔊' → ∃ 𝓕' : FamilyThroughAnchor 𝔊' φ0', 𝓕'.χ0 = χ'

def BaseChangeMapUnique : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (D' : Datum B) (L : DatumLiesOver D D') (𝔊' : Loci D' c) (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ) (𝓕' : FamilyThroughAnchor 𝔊' φ0')
    (f₁ f₂ : 𝓕'.TT →+* 𝓕.TT), ContainsBadPlacesAbove D D' → IsFamilyBaseChangeMap 𝓕' 𝓕 L f₁ → IsFamilyBaseChangeMap 𝓕' 𝓕 L f₂ → f₁ = f₂

def HeckePolynomialRootPowers : Prop := ∀ [CanP], Up → WeightRingProperties → FamilyThroughAnchorTheorems →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (D' : Datum B) (τ : ∀ n, AbstractLevelHeckeAlgebra D' c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT D' c →+* bT D c),
    (∀ t n, (τT t).at n = τ n (t.at n)) →
    (∀ᶠ n in NatHyperfilter₂, ∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e →
      PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial D' c n w').map (τ n))) →
    ∀ (w' : ℕ → RamanujanSelberg.Pl D'.K) (w : ℕ → RamanujanSelberg.Pl D.K) (e : ℕ), Off D' w' → Off D w → (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) e) →
      PowRoots D.N e (𝓕.FamilyHeckePolynomial w) ((LimitHeckePolynomial₂ D' c w').map (𝓕.πT.comp τT))

def N_join : Prop := AnchorBaseChangeIsAnchor → ExistsBaseChangeFamily → BaseChangeMapUnique → HeckePolynomialRootPowers → FamilyBaseChangeImplication
end ArtinGalois.Fam.F9_one
