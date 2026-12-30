import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.CyclicDescentHeckeAlgebra
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.CyclicDescentUnramified
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def PBr : Prop := ∀ [CanP], ArtinGalois.Fam.FixedComponentDescentParts.Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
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
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions → (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) →
  (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) →
  ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → ∀ 𝓕 : FamilyThroughAnchor 𝔊1 φ,
    ∃ t : 𝓕'.TT →+* 𝓕.TT, IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t ∧ CarriesClassicalPointsToBaseChange 𝓕' 𝓕 t ∧ RingHom.ker t ≤ RingHom.ker x'

def BaseChangeMapKernel : Prop := ∀ [CanP], ArtinGalois.Fam.FixedComponentDescentParts.Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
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
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions → (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) →
  (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) →
  ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → ∀ 𝓕 : FamilyThroughAnchor 𝔊1 φ,
    ∀ t : 𝓕'.TT →+* 𝓕.TT, IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t → CarriesClassicalPointsToBaseChange 𝓕' 𝓕 t → RingHom.ker t ≤ RingHom.ker x' →
      RingHom.ker t = Q

def BaseChangeMapFractionField : Prop := ∀ [CanP], ArtinGalois.Fam.FixedComponentDescentParts.Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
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
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions → (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) →
  (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) →
  ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → ∀ 𝓕 : FamilyThroughAnchor 𝔊1 φ,
    ∀ t : 𝓕'.TT →+* 𝓕.TT, IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t → CarriesClassicalPointsToBaseChange 𝓕' 𝓕 t → RingHom.ker t ≤ RingHom.ker x' → RingHom.ker t = Q →
      ∀ a : 𝓕.TT, ∃ u v, t v ≠ 0 ∧ t v * a = t u



def N_join : Prop := PBr → BaseChangeMapFractionField → ArtinGalois.Fam.CyclicDescentUnramified.BaseChangeMapOfLevel
end ArtinGalois.Fam.CyclicDescentHeckeAlgebra
