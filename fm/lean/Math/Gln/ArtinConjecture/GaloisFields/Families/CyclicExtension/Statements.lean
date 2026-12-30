import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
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

def MvP {A : Fld} (g : AbsGaloisRat) (v v' : RamanujanSelberg.Pl A) : Prop := ∃ P, Lies P v ∧ Lies (g • P) v'
structure Cyc {D D' : Datum B} (A : F0 D) (A' : F0 D') (f : ℕ) where
  L : DatumLiesOver D D'
  cF : ArtinGalois.Data.CycExt f D.F D'.F
  hK : D'.K = D.K ⊔ D'.F
  cK : ArtinGalois.Data.CycExt f D.K D'.K
  γ : AbsGaloisRat
  hγ : γ ∈ Gal D.K ∧ ∀ g ∈ Gal D.K, ∃ m : ℕ, (γ ^ m)⁻¹ * g ∈ Gal D'.K
  same : A'.ψ = A.ψ ∧ A'.ω = A.ω ∧ A'.cc = A.cc ∧ A'.Gv = A.Gv ∧ A'.Pv = A.Pv
  lev : D'.nn = D.nn.map (RingOfIntegers.mapRingHom (IntermediateField.inclusion L.hF).toRingHom)
  σ : WeightGroup D' × Dg D' →* WeightGroup D' × Dg D'
  cont : Continuous σ
  σW : ∀ (v v' : D'.P) (x x' : D'.F) (u : (v.1.adicCompletionIntegers D'.F)ˣ) (u' : (v'.1.adicCompletionIntegers D'.F)ˣ),
    MvP γ v.1 v'.1 → (x' : Qb) = γ x →
    ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F) = algebraMap D'.F _ x →
    ((u' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = algebraMap D'.F _ x' →
    σ (QuotientGroup.mk (atv v u), 1) = (QuotientGroup.mk (atv v' u'), 1)
  σD : ∀ i i', (∀ᶠ n in NatHyperfilter₂, MvP γ (D'.q i n) (D'.q i' n)) → ∀ z,
    σ (1, Multiplicative.ofAdd (Pi.single i z)) = (1, Multiplicative.ofAdd (Pi.single i' z))

section
variable {D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
def Cyc.sS (c : Coef B) : WeightDiamondIwasawaAlgebra D' c →+* WeightDiamondIwasawaAlgebra D' c := iwasawaAlgebraMap (RingHom.id _) Y.σ Y.cont
def Cyc.IsGam (𝓕' : FamilyThroughAnchor 𝔊' φ0') (g : 𝓕'.TT ≃+* 𝓕'.TT) : Prop :=
  (∀ s, g (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra D' c) _ (Y.sS c s)) ∧
  ∀ w w', Off D' w → (∀ᶠ n in NatHyperfilter₂, MvP Y.γ (w n) (w' n)) → (𝓕'.FamilyHeckePolynomial w).map g = 𝓕'.FamilyHeckePolynomial w'
def Cyc.Spl (_Y : Cyc A A' f) : Prop := ∀ P, ArtinGalois.Data.Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F
def Cyc.diag (c : Coef B) : Ideal (WeightDiamondIwasawaAlgebra D' c) := RingHom.ker (Y.L.sm c)
def Cyc.IsBaseChangedComponent (𝓕' : FamilyThroughAnchor 𝔊' φ0') (Q : Ideal 𝓕'.TT) : Prop :=
  Q ∈ ((Y.diag c).map (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)).minimalPrimes
abbrev Cyc.Ch (_Y : Cyc A A' f) : Type := {η : Gal D.K →* ℂˣ // ∀ g : Gal D.K, g.1 ∈ Gal D'.K → η g = 1}
end
def galoisCharacterValue {K : Fld} (η : Gal K →* ℂˣ) (g : AbsGaloisRat) : ℂ := if h : g ∈ Gal K then η ⟨g, h⟩ else 0
def EulTw (B : Base) {K : Fld} [NumberField K] {n : ℕ} (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (η : Gal K →* ℂˣ)
    (P : (Ql B.p)[X]) : Prop :=
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin n → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
    ∀ (i : Qb →+* (lf w).Kb) (Φ : (lf w).W) (g : AbsGaloisRat), RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg Φ = -1 → RegularReciprocity.St.IsWeilGroupImage i Φ g →
      P = ∏ j with (∀ u g', LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u g' → (U j).ρ u 0 0 * galoisCharacterValue η g' = 1),
        (1 - C (B.iC.symm ((U j).ρ Φ 0 0 * galoisCharacterValue η g)) * X)

def ForallCyclicExtensionSetting (P : ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (_ : Cyc A A' f)
    (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕0 : FamilyThroughAnchor 𝔊 φ0) (_ : Axis A 𝓕0) (𝔊' : Loci D' c) (φ0' : RamanujanSelberg.G D'.K D'.N → ℂ)
    (𝓕' : FamilyThroughAnchor 𝔊' φ0'), (𝓕'.TT →+* 𝓕0.TT) → Prop) : Prop :=
  ∀ B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0, Seed A c φ0 → Seed A' c φ0' → (∃ Ω, A'.IsDisjointTotallyRealField Ω) → IsFamilyBaseChangeMap 𝓕' 𝓕0 Y.L t0 →
    P B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0

def SeedIsBaseChange : Prop := ∀ (B : Base) (D D' : Datum B) (c : Coef B) (A : F0 D) (A' : F0 D') (f : ℕ) (_ : Cyc A A' f) φ0 φ0',
  Seed A c φ0 → Seed A' c φ0' → IsCuspidalBaseChange₃ φ0 φ0' ∧ ContainsBadPlacesAbove D D'
def CyclicGeneratorAction : Prop := ForallCyclicExtensionSetting fun _ D D' c _ _ f Y _ _ _ _ _ _ 𝓕' t0 => (∃! g, Y.IsGam 𝓕' g) ∧
  (∀ g, Y.IsGam 𝓕' g → ∀ a, t0 (g a) = t0 a) ∧
  (Y.Spl → (∃ (_ : NeZero f) (m : ℕ) (e' : WeightDiamondIwasawaAlgebra D' c ≃ₐ[c.O] ArtinGalois.FA.B0 c.O m f) (e : WeightDiamondIwasawaAlgebra D c ≃ₐ[c.O] MvPowerSeries (Fin m) c.O),
      (∀ s, e' (Y.sS c s) = ArtinGalois.FA.cyclicVariableShift c.O m f (e' s)) ∧ ∀ s, e (Y.L.sm c s) = ArtinGalois.FA.diag c.O m f (e' s)) ∧
    ∀ Q, Y.IsBaseChangedComponent 𝓕' Q → Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = Y.diag c)

def ComponentAnchorEtale : Prop := ForallCyclicExtensionSetting fun B _ D' c _ _ _ Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → ∀ (Q : Ideal 𝓕'.TT) [Q.IsPrime],
  Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 →
  (∃ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' ∧ 𝓕'.Appr χ' x' (fun _ => φ') ∧
    Q ≤ RingHom.ker x') ∧ Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra D' c) Q

abbrev Datum.lev (D : Datum B) (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) (nn : Ideal (𝓞 D.F))
    (hnn : nn ≠ ⊥) : Datum B :=
  { D with S0 := S, hS0 := fun v hv => h (D.hS0 v hv), qS := hq, nn := nn, hnn := hnn }
def FixedComponentCyclicDescent : Prop := ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∃ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ ∧ IsCuspidalBaseChange₃ φ φ') ∧
  ((∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∃ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥) (φ : RamanujanSelberg.G D.K D.N → ℂ), IsCuspidalBaseChange₃ φ φ' ∧ (D.lev S h hq nn hnn).SatisfiesStandingConditions ∧
    (∃ χ : Arith (D.lev S h hq nn hnn), Anchor χ φ) ∧
    (∀ w : RamanujanSelberg.Pl D.K, (∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F) → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) ∧
    ∀ 𝔊1 : Loci (D.lev S h hq nn hnn) c, Canon 𝔊1 → Nonempty (FamilyThroughAnchor 𝔊1 φ) ∧ ∀ 𝓕 : FamilyThroughAnchor 𝔊1 φ,
      ∃ t : 𝓕'.TT →+* 𝓕.TT,
      IsHeckeRootPowerMap (D := D.lev S h hq nn hnn) 𝓕' 𝓕 (Y.L.sm c) t ∧ RingHom.ker t = Q ∧
      (∀ a : 𝓕.TT, ∃ u v, t v ≠ 0 ∧ t v * a = t u) ∧
      ∀ (w : RamanujanSelberg.Pl D.K) (w' : RamanujanSelberg.Pl D'.K), (B.p : 𝓞 D.K) ∉ w.asIdeal → PlaceLiesAbove w' w →
        (∀ P, Lies P w → ∀ s ∈ Gal D.K, ∃ s' ∈ Ine P ⊓ Gal D.K, s'⁻¹ * s ∈ Gal D'.K) →
        (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
          ∀ j, ∃ η : Y.Ch, ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
            (U j).ρ u 0 0 = galoisCharacterValue η.1 s) ∧
        ∃ H : Y.Ch → 𝓕.TT[X], (𝓕'.FamilyHeckePolynomial fun _ => w').map t = ∏ᶠ η, H η ∧ ∀ η,
          (∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
            (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η.1 (P n)) ∧ PolynomialTendsto P ((H η).map x)) ∧
          ∀ P, EulTw B w φ η.1 P → (H η).natDegree = P.natDegree)

def FamilyComparisonProposition : Prop := AllAx fun B D c A _ _ _ _ => ∀ u : RamanujanSelberg.Pl D.F,
  ∃ (P : (WeightDiamondIwasawaAlgebra D c)[X]) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)), P.Monic ∧
    (∀ e ∈ l, (B.p : 𝓞 D.K) ∉ e.2.1.asIdeal ∧ ¬ PlaceLiesAbove e.2.1 u) ∧
    ∀ (c' : Coef B) (hc : c.Ep ≤ c'.Ep) (𝔊' : Loci D c') φ0' (𝓕0 : FamilyThroughAnchor 𝔊' φ0'), Seed A c' φ0' →
      let P' : (WeightDiamondIwasawaAlgebra D c')[X] := P.map (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc))
      let t0 : 𝓕0.TT := (l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum
      (aeval t0 P' = 0 ∧ aeval t0 (derivative P') ≠ 0) ∧
      ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] (ι0 : 𝓕0.TT →+* 𝕂), Function.Injective ι0 →
      ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) nn hnn (𝔊1 : Loci (D.lev S h hq nn hnn) c') φ
        (𝓕1 : FamilyThroughAnchor 𝔊1 φ) (ι : 𝓕1.TT →+* 𝕂), (∀ e ∈ l, ¬ D.LiesAbovePlaceSet₂ S e.2.1) → (∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
        Function.Injective ι → (∀ s : WeightDiamondIwasawaAlgebra D c', ι (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c') _ s) = ι0 (algebraMap _ _ s)) →
        let t1 : 𝓕1.TT := (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum
        P'.eval₂ (ι0.comp (algebraMap _ _)) (ι t1) = 0 ∧
        (ι t1 = ι0 t0 → ∃ e : 𝓕1.TT ≃+* 𝓕0.TT, ι0.comp e.toRingHom = ι ∧
          ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕0.FamilyHeckePolynomial w)
end ArtinGalois.Fam
