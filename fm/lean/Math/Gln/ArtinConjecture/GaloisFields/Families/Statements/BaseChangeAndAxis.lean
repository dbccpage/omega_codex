import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

def EOv {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {v : RamanujanSelberg.Pl A} {v' : RamanujanSelberg.Pl A'}
    (e : LocalCorrespondence.Ext (lf v) (lf v')) : Prop := letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over
structure DatumLiesOver (D D' : Datum B) where
  hF : D.F ≤ D'.F
  reach : Reach D.K D'.K
  hP : ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, PlaceLiesAbove v' v
  ρ : Fin D'.r → Fin D.r
  hR : ∀ᶠ n in NatHyperfilter₂, (∀ i', PlaceLiesAbove (D'.q i' n) (D.q (ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (ρ i') n)) ∧
    (∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', ρ i' = i ∧ v' = D'.q i' n) ∧
    (∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F) ∧
    (∀ i' (e : LocalCorrespondence.Ext (lf (D.q (ρ i') n)) (lf (D'.q i' n))), EOv hF e → e.f (D.unif (ρ i') n) = D'.unif i' n) ∧
    ∀ i' (y : 𝓞 D.F) (y' : 𝓞 D'.F) (t : (𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal)ˣ) (t' : (𝓞 D'.F ⧸ (D'.q i' n).asIdeal)ˣ),
      ((y' : D'.F) : Qb) = ((y : D.F) : Qb) → (t : 𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : 𝓞 D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (ρ i') n t
  ν : WeightGroup D' × Dg D' →* WeightGroup D × Dg D
  cont : Continuous ν
  νW : ∀ (v' : D'.P) (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)), EOv hF e →
    ∀ (x' : (v'.1.adicCompletionIntegers D'.F)ˣ) (x : (v.1.adicCompletionIntegers D.F)ˣ),
      e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = (x : v.1.adicCompletionIntegers D.F) →
      ν (QuotientGroup.mk (atv v' x'), 1) = (QuotientGroup.mk (atv v x), 1)
  νD : ∀ z : Fin D'.r → ℤ_[B.p],
    ν (1, Multiplicative.ofAdd z) = (1, Multiplicative.ofAdd fun i => ∑ i' with ρ i' = i, z i')
def ContainsBadPlacesAbove (D D' : Datum B) : Prop := ∀ v' v, PlaceLiesAbove v' v → v ∈ D.S0 → v' ∈ D'.S0
def DatumLiesOver.sm {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) : WeightDiamondIwasawaAlgebra D' c →+* WeightDiamondIwasawaAlgebra D c := iwasawaAlgebraMap (RingHom.id _) L.ν L.cont
def HasLevelFixedVector (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ k ∈ Ucg w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g

section bc
variable {D' : Datum B} {𝔊 : Loci D c} {𝔊' : Loci D' c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
def IsHeckeRootPowerMap (𝓕' : FamilyThroughAnchor 𝔊' φ0') (𝓕 : FamilyThroughAnchor 𝔊 φ0) (s : WeightDiamondIwasawaAlgebra D' c →+* WeightDiamondIwasawaAlgebra D c) (f : 𝓕'.TT →+* 𝓕.TT) : Prop :=
  (∀ a, f (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ a) = algebraMap (WeightDiamondIwasawaAlgebra D c) _ (s a)) ∧
  ∀ (w' : ℕ → RamanujanSelberg.Pl D'.K) (w : ℕ → RamanujanSelberg.Pl D.K) (e : ℕ), Off D' w' → Off D w → (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) e) →
    PowRoots D.N e (𝓕.FamilyHeckePolynomial w) ((𝓕'.FamilyHeckePolynomial w').map f)
def IsFamilyBaseChangeMap (𝓕' : FamilyThroughAnchor 𝔊' φ0') (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : DatumLiesOver D D') (f : 𝓕'.TT →+* 𝓕.TT) : Prop :=
  IsHeckeRootPowerMap 𝓕' 𝓕 (L.sm c) f ∧ (∀ a' : 𝓕'.A, ∃ a : 𝓕.A, f (algebraMap _ _ a') = algebraMap _ _ a) ∧
  (∀ x, 𝓕.LiesOverAnchor x → 𝓕'.LiesOverAnchor (x.comp f)) ∧
  ∃ h : 𝓕.A, 𝓕.x0 h ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 →
    ∃ χ' Fs', 𝓕'.Appr χ' (x.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n)
end bc

def FamilyBaseChangeTheorem : Prop := AllF fun B D c _ φ0 𝓕 => ∀ (D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D'.SatisfiesStandingConditions → D'.IsGal →
  ∀ φ0' : RamanujanSelberg.G D'.K D'.N → ℂ, IsCuspidalBaseChange₃ φ0 φ0' → HasLevelFixedVector D' φ0' → (∀ w, ¬ D'.LiesAbovePlaceSet₂ D'.S0 w → ArtinGalois.Aut.Unr w φ0') → NonAb B φ0' →
  (∃ χ : Arith D', (∀ g : WeightGroup D', χ.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) ∧ Anchor χ φ0') ∧
  ∀ 𝔊' : Loci D' c, Canon 𝔊' → (∃ 𝓕' : FamilyThroughAnchor 𝔊' φ0', ∀ g : WeightGroup D', 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) ∧
    ∀ 𝓕' : FamilyThroughAnchor 𝔊' φ0', (∀ g : WeightGroup D', 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) → ∃! f, IsFamilyBaseChangeMap 𝓕' 𝓕 L f

def FamilyChangeOfDatum : Prop := AllF fun B D c _ φ0 𝓕 =>
  (∀ (D' : Datum B) (L : DatumLiesOver D D') (𝔊' : Loci D' c) φ0' (𝓕' : FamilyThroughAnchor 𝔊' φ0') f, D'.F = D.F → D'.K = D.K → ContainsBadPlacesAbove D D' →
    IsCuspidalBaseChange₃ φ0 φ0' → IsFamilyBaseChangeMap 𝓕' 𝓕 L f → Function.Bijective f) ∧
  ∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∉ w.asIdeal → UnrAt w φ0 → ∃ (H : 𝓕.TT[X]) (h : 𝓕.A), 𝓕.x0 h ≠ 0 ∧
    ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 → ∃ a : ℕ → Multiset ℂ,
      (∀ᶠ n in NatHyperfilter₂, SatAt w (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp B (a n)) (H.map x)

abbrev Germ (D : Datum B) (c : Coef B) : Type := MvPowerSeries (Fin D.r) c.Ep
def ToGerm {T : Type} [CommRing T] [Algebra (WeightDiamondIwasawaAlgebra D c) T] (x : T →+* Ql B.p) (g : T →+* Germ D c) : Prop :=
  (∀ o : c.O, g (algebraMap (WeightDiamondIwasawaAlgebra D c) T (algebraMap c.O _ o)) = MvPowerSeries.C (⟨o.1, o.2.1⟩ : c.Ep)) ∧
  (∀ w : WeightGroup D, g (algebraMap (WeightDiamondIwasawaAlgebra D c) T (ArtinSoluble.Iwasawa.of c.O (w, 1))) = 1) ∧
  (∀ i, g (algebraMap (WeightDiamondIwasawaAlgebra D c) T (ArtinSoluble.Iwasawa.of c.O (1, Multiplicative.ofAdd (Pi.single i 1)))) =
    1 + MvPowerSeries.X i) ∧
  ∀ t, ((MvPowerSeries.constantCoeff (g t) : c.Ep) : Ql B.p) = x t
abbrev Datum.chg (D : Datum B) (kk : Fld) (hkk : kk ≤ B.E ⊔ D.F) (vv : RamanujanSelberg.Pl kk) (hvv : (B.p : 𝓞 kk) ∈ vv.asIdeal) (u : Bool)
    (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥) : Datum B :=
  { D with kk := kk, hkk := hkk, vv := vv, hvv := hvv, usesPlaceSet := u, nn := nn, hnn := hnn }
def FamilyGermAtOrigin : Prop := AllF fun _ D c _ φ0 𝓕 => 𝓕.χ0.IsOrigin →
  (∃! g : 𝓕.A →+* Germ D c, ToGerm 𝓕.x0 g) ∧ (∃! x, 𝓕.LiesOverAnchor x) ∧
  (∀ x, 𝓕.LiesOverAnchor x → ∃! g : 𝓕.TT →+* Germ D c, ToGerm x g) ∧
  ∀ kk hkk vv hvv u nn hnn (𝔊' : Loci (D.chg kk hkk vv hvv u nn hnn) c) (𝓕' : FamilyThroughAnchor 𝔊' φ0)
    (g : 𝓕.A →+* Germ D c) (g' : 𝓕'.A →+* Germ (D.chg kk hkk vv hvv u nn hnn) c), 𝓕'.χ0.IsOrigin →
    ToGerm 𝓕.x0 g → ToGerm 𝓕'.x0 g' →
    ∀ w, Off D w → (𝓕.H w).map g = (𝓕'.H w).map g'

def Datum.S0p (D : Datum B) : Prop := ∀ v, v ∈ D.S0 ↔ (B.p : 𝓞 D.F) ∈ v.asIdeal
abbrev F0.IW (A : F0 D) (c : Coef B) : Type := ArtinSoluble.Iwasawa c.WW A.Wax
def F0.EvI (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p) : Prop :=
  (∀ o : c.O, e (algebraMap c.O _ o) = o) ∧ ∀ g, e (ArtinSoluble.Iwasawa.of c.O g) = η g
structure Axis (A : F0 D) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) where
  j : WeightGroup D →* A.Wax
  hj : A.IsWeightToAxisArtinMap j
  α : 𝓕.TT →+* A.AxisIwasawaAlgebra c
  αS : ∀ s, α (algebraMap (WeightDiamondIwasawaAlgebra D c) _ s) =
    iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.1.comp continuous_fst) s
  αH : ∀ w, Off D w → A.IsInducedFrobeniusPolynomial c w ((𝓕.FamilyHeckePolynomial w).map α)
  αR : ∀ i w Φ Hp Hm, OvR D i w → (∀ n, LocalCorrespondence.LF.deg (Φ n) = -1) → 𝓕.IsBlk w Φ Hp Hm → A.IsInducedFrobeniusPolynomial c w ((Hp * Hm).map α)
  cl : ∀ η e φ, IsOfFinOrder η → A.EvI η e → A.IsPi η φ →
    ∃ χ : Arith D, χ.μ = η.comp j ∧ Anchor χ φ ∧ 𝓕.Appr χ (e.comp α) fun _ => φ
  αW : 𝓕.HeckeRingScalarExtension →+* A.IW c
  αWT : ∀ t, αW (𝓕.toW t) = ArtinSoluble.Iwasawa.mapCoeff _ (oW c) (α t)
  αWS : ∀ s, αW (𝓕.sW s) = iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.1.comp continuous_fst) s
namespace Axis
variable {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} (a : Axis A 𝓕)
def PP : Ideal 𝓕.TT := (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical.comap a.α
def ExtendedHeckeIdeal : Ideal 𝓕.HeckeRingScalarExtension := (Ideal.span {(B.p : A.IW c)}).radical.comap a.αW
end Axis
def Seed (A : F0 D) (c : Coef B) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) : Prop := D.SatisfiesStandingConditions ∧ D.S0p ∧ A.ValIn c ∧ A.IsPi 1 φ0

def FamilyAxisTheorem : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B) φ0, Seed A c φ0 →
  ((∃ χ : Arith D, χ.IsOrigin ∧ Anchor χ φ0) ∧ ∀ w, UnrAt w φ0) ∧
  ∀ 𝔊 : Loci D c, Canon 𝔊 → Nonempty (FamilyThroughAnchor 𝔊 φ0) ∧ ∀ 𝓕 : FamilyThroughAnchor 𝔊 φ0, 𝓕.χ0.IsOrigin ∧ Nonempty (Axis A 𝓕) ∧
    ∀ ζ, 𝓕.IsCen ζ → ∀ (s : AbsGaloisRat) (h : FamilyThroughAnchor.GaloisSubgroupOfK D), h.1 = ArtinSoluble.ofAbsGaloisRat B.p s → 𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ B.b)
def AllAx (P : ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0),
    Axis A 𝓕 → Prop) : Prop := ∀ B D c A 𝔊 φ0 𝓕 a, Seed A c φ0 → P B D c A 𝔊 φ0 𝓕 a

def IsLimField (p : ℕ) (L : ℕ → Fld) : Prop := ∃ (N : Fld) (b : ℕ), FiniteDimensional ℚ N ∧ ∀ᶠ n in NatHyperfilter₂, ∃ (M : Fld) (k : ℕ),
  N ≤ M ∧ L n ≤ M ∧ (∀ g ∈ Gal N, ∀ x ∈ M, g x ∈ M) ∧ (Gal M).relIndex (Gal N) = p ^ k ∧ k ≤ b ∧
  ∃ T : Finset ℕ, T.card ≤ b ∧ (∀ l ∈ T, l.Prime) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∀ l ∈ T, (l : Zb) ∉ P) → Ine P ⊓ Gal N ≤ Gal M
def AxisOpenLocus : Prop := AllAx fun B D _ A _ _ 𝓕 a => ∀ Ω, A.IsDisjointTotallyRealField Ω →
  ∀ (m : ℕ) (L : ℕ → ℕ → Fld) (e : ℕ → ℕ) [∀ n, NumberField (L m n)], IsLimField B.p (L m) →
    (∀ᶠ n in NatHyperfilter₂, L 0 n = D.K ∧ (∀ i < m, ArtinGalois.Data.CycExt (e i) (L i n) (L (i + 1) n)) ∧ ¬ A.TildeCompositumField ≤ L m n) →
    ∃ h₁ h₂ : 𝓕.TT, (∀ x, 𝓕.LiesOverAnchor x → x h₁ ≠ 0) ∧ h₂ ∉ a.PP ∧
      ∀ χ x Fs, 𝓕.Appr χ x Fs → (x h₁ ≠ 0 ∨ x h₂ ≠ 0) → ∀ᶠ n in NatHyperfilter₂, ∃ φ' : RamanujanSelberg.G (L m n) D.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ'
end ArtinGalois.Fam
