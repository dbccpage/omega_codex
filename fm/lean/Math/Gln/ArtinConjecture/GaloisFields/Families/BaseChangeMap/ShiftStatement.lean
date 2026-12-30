import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.ShiftedDatumTransfer
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

abbrev sq (D : Datum B) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ) (hσ : Function.Injective σ)
    (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'') : Datum B :=
  { D with
    S0 := S''
    hS0 := fun v hv => h'' (D.hS0 v hv)
    q := fun i n => D.q i (σ n)
    hq := fun x y e => by
      have := @D.hq (x.1, σ x.2) (y.1, σ y.2) e
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 (hσ this.2)
    qS := hq''
    qt := fun i n => D.qt i (σ n)
    hqt := fun i n => D.hqt i (σ n)
    q_splitsCompletely := fun i n => D.q_splitsCompletely i (σ n)
    qnorm := fun i n => by
      have e := congrArg (ZMod.castHom (pow_dvd_pow B.p (hle n)) (ZMod (B.p ^ n))) (D.qnorm i (σ n))
      rwa [map_natCast, map_one] at e
    unif := fun i n => D.unif i (σ n)
    hunif := fun i n => D.hunif i (σ n)
    lg := fun i n => (AddMonoidHom.toMultiplicative
      (ZMod.castHom (pow_dvd_pow B.p (hle n)) (ZMod (B.p ^ n))).toAddMonoidHom).comp (D.lg i (σ n))
    hlg := fun i n => by
      intro z
      obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow B.p (hle n)) (ZMod (B.p ^ n)))
        (Multiplicative.toAdd z)
      obtain ⟨t, ht⟩ := D.hlg i (σ n) (Multiplicative.ofAdd a)
      exact ⟨t, by simp only [MonoidHom.coe_comp, Function.comp_apply, ht]; exact ha⟩ }

def ExistsLargerSetAndShift : Prop := ∀ (B : Base) (D D' : Datum B) (S : Finset (RamanujanSelberg.Pl D.F)), ∃ (S'' : Finset (RamanujanSelberg.Pl D'.F)) (σ : ℕ → ℕ),
  D'.S0 ⊆ S'' ∧ (∀ (v' : RamanujanSelberg.Pl D'.F) v, PlaceLiesAbove v' v → v ∈ S → v' ∈ S'') ∧ (∀ v' ∈ S'', v' ∈ D'.S0 ∨ ∃ v ∈ S, PlaceLiesAbove v' v) ∧
  Function.Injective σ ∧ (∀ n, n ≤ σ n) ∧ (∀ᶠ n in NatHyperfilter₂, σ n = n) ∧ ∀ i n, D'.q i (σ n) ∉ S''

def AnchorCharacterPullback : Prop := ∀ [CanP], ArtinGalois.Fam.FixedComponentDescentParts.Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  (∀ w : RamanujanSelberg.Pl D.K, (∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F) → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions →
  (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) →
  ∀ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ → ∀ g, χ'.μ g = χ.μ (Y.L.ν (g, 1)).1

def BasePointFixedVectorAtLargerSet : Prop := AutomorphicInputs → ∀ (B : Base) (D' : Datum B) (χ' : Arith D') (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), D'.SatisfiesStandingConditions → Anchor χ' φ' →
  ∀ S'' h'' σ hσ hle hq'', HasLevelFixedVector (sq D' S'' h'' σ hσ hle hq'') φ'

def FamilyAtLargerSetComparison : Prop := ∀ [CanP], ArtinGalois.Fam.FixedComponentDescentParts.Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  ∀ S'' h'' σ hσ hle hq'', (∀ᶠ n in NatHyperfilter₂, σ n = n) → (sq D' S'' h'' σ hσ hle hq'').SatisfiesStandingConditions →
  HasLevelFixedVector (sq D' S'' h'' σ hσ hle hq'') φ' →
  ∀ 𝔊'' : Loci (sq D' S'' h'' σ hσ hle hq'') c, Canon 𝔊'' → ∀ 𝓕'' : FamilyThroughAnchor 𝔊'' φ', (∀ g, 𝓕''.χ0.μ g = χ'.μ g) →
  ∃ E : 𝓕'.TT →+* 𝓕''.TT,
    (∀ s : WeightDiamondIwasawaAlgebra D' c, E (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT s) = algebraMap (WeightDiamondIwasawaAlgebra (sq D' S'' h'' σ hσ hle hq'') c) 𝓕''.TT s) ∧
    (∀ w : ℕ → RamanujanSelberg.Pl D'.K, (∀ᶠ n in NatHyperfilter₂, ¬ D'.LiesAbovePlaceSet₂ ↑S'' (w n)) → (𝓕'.FamilyHeckePolynomial w).map E = 𝓕''.FamilyHeckePolynomial w) ∧
    (∀ y, 𝓕''.LiesOverAnchor y → y.comp E = x') ∧
    ∃ h0 : 𝓕''.A, 𝓕''.x0 h0 ≠ 0 ∧ ∀ χ y Fs, 𝓕''.Appr χ y Fs → y (algebraMap _ _ h0) ≠ 0 →
      ∃ χ1 Fs1, 𝓕'.Appr χ1 (y.comp E) Fs1 ∧
        ∀ᶠ n in NatHyperfilter₂, ∀ (K : Fld) [NumberField K] (ψ : RamanujanSelberg.G K B.p → ℂ), IsCuspidalBaseChange₃ ψ (Fs n) → IsCuspidalBaseChange₃ ψ (Fs1 n)

def N_join : Prop := FamilyAtLargerSetComparison → ArtinGalois.Fam.CyclicDescentHeckeAlgebra.PBr
end ArtinGalois.Fam.ShiftedDatumTransfer
