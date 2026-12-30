import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.RationalEulerStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.FixedComponentDescentParts
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def Hyp [CanP] : Prop := Up ∧ AutomorphicInputs ∧ CoefficientRingProperties ∧ WeightRingProperties ∧ FinOrderCharsZariskiDense ∧ FamilyThroughAnchorTheorems ∧ BaseChangeTowerProperties ∧ ArtinGalois.FA.F_degree ∧ L7b ∧ FamilyLevelIndependence ∧
  FamilyBaseChangeTheorem ∧ FamilyChangeOfDatum ∧ FamilyAxisTheorem ∧ CyclicGeneratorAction ∧ ComponentAnchorEtale ∧ InvariantCyclicDescent ∧ TwistedEulerPolynomialRational

def CarriesClassicalPointsToBaseChange [CanP] {B : Base} {D D' : Datum B} {c : Coef B} {𝔊 : Loci D c} {𝔊' : Loci D' c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0') (𝓕 : FamilyThroughAnchor 𝔊 φ0) (t : 𝓕'.TT →+* 𝓕.TT) : Prop :=
  ∃ h : 𝓕.A, 𝓕.x0 h ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 →
    ∃ χ' Fs', 𝓕'.Appr χ' (x.comp t) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n)

def AnchorFixedByGenerator : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B _ D' _ _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → IsAlmostSphericalCuspForm φ' ∧ IsGaloisConjugateForm Y.γ φ' φ'

def DescentBaseChangeMap : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  ∃ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions ∧
    (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) ∧
    (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) ∧
    (∀ w : RamanujanSelberg.Pl D.K, (∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F) → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) ∧
    ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → Nonempty (FamilyThroughAnchor 𝔊1 φ) ∧ ∀ 𝓕 : FamilyThroughAnchor 𝔊1 φ,
      ∃ t : 𝓕'.TT →+* 𝓕.TT, IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t ∧ RingHom.ker t = Q ∧
        (∀ a : 𝓕.TT, ∃ u v, t v ≠ 0 ∧ t v * a = t u) ∧ CarriesClassicalPointsToBaseChange 𝓕' 𝓕 t

def DescentParameterTotallyRamified : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' _ _ _ f Y _ _ _ _ _ _ 𝓕' _ => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  ∀ (w : RamanujanSelberg.Pl D.K) (w' : RamanujanSelberg.Pl D'.K), (B.p : 𝓞 D.K) ∉ w.asIdeal → PlaceLiesAbove w' w →
    (∀ P, Lies P w → ∀ s ∈ Gal D.K, ∃ s' ∈ Ine P ⊓ Gal D.K, s'⁻¹ * s ∈ Gal D'.K) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
      ∀ j, ∃ η : Y.Ch, ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
        (U j).ρ u 0 0 = galoisCharacterValue η.1 s

def PProd : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), (D.lev S h hq nn hnn).SatisfiesStandingConditions → (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) →
  (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) →
  (∀ w : RamanujanSelberg.Pl D.K, (∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F) → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
  ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → ∀ (𝓕 : FamilyThroughAnchor 𝔊1 φ) (t : 𝓕'.TT →+* 𝓕.TT),
  IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t → RingHom.ker t = Q →
  (∀ a : 𝓕.TT, ∃ u v, t v ≠ 0 ∧ t v * a = t u) → CarriesClassicalPointsToBaseChange 𝓕' 𝓕 t →
  ∀ (w : RamanujanSelberg.Pl D.K) (w' : RamanujanSelberg.Pl D'.K), (B.p : 𝓞 D.K) ∉ w.asIdeal → PlaceLiesAbove w' w →
    (∀ P, Lies P w → ∀ s ∈ Gal D.K, ∃ s' ∈ Ine P ⊓ Gal D.K, s'⁻¹ * s ∈ Gal D'.K) →
    (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
      ∀ j, ∃ η : Y.Ch, ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
        (U j).ρ u 0 0 = galoisCharacterValue η.1 s) →
    ∃ H : Y.Ch → 𝓕.TT[X], (𝓕'.FamilyHeckePolynomial fun _ => w').map t = ∏ᶠ η, H η ∧ ∀ η,
      (∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
        (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η.1 (P n)) ∧ PolynomialTendsto P ((H η).map x)) ∧
      ∀ P, EulTw B w φ η.1 P → (H η).natDegree = P.natDegree

def N_join : Prop := AnchorFixedByGenerator → DescentBaseChangeMap → DescentParameterTotallyRamified → PProd → FixedComponentDescentOfInputs
end ArtinGalois.Fam.FixedComponentDescentParts
