import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F12_three
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def tB (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) : bT D c :=
  (l.map fun e => (e.1 : bT D c) * (LimitHeckePolynomial₂ D c fun _ => e.2.1).coeff e.2.2).sum

abbrev XX (C : Cx D c H) (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x) : Type :=
  (ArtinGaloisProofs.F8F_rec.base ls hls).X C
def mkX (C : Cx D c H) (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x) : bT D c →+* XX C ls hls :=
  (Ideal.Quotient.mk _).comp (ArtinGaloisProofs.F8F_rec.base ls hls).incl
def sX (C : Cx D c H) (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x) : WeightDiamondIwasawaAlgebra D c →+* XX C ls hls :=
  (Ideal.Quotient.mk _).comp (algebraMap (ArtinGaloisProofs.F8F_rec.base ls hls).A (ArtinGaloisProofs.F8F_rec.base ls hls).T)

def SubringGeneratedByImages {R R' T : Type} [CommRing R] [CommRing R'] [CommRing T] (f : R →+* T) (g : R' →+* T) : Subring T :=
  Subring.closure (Set.range f ∪ Set.range g)

def SeparatesAboveOrigin {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) : Prop :=
  ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), χ.IsOrigin → LiesOverCharacter χ y → 𝔊.occ (Ql B.p) y →
    y (tB l) = 𝓕.x0 (𝓕.π (tB l)) → y = 𝓕.x0.comp 𝓕.π
end

def Sep [CanP] : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
  (𝓕 : FamilyThroughAnchor 𝔊 φ0), Axis A 𝓕 → Seed A c φ0 → ∀ u : RamanujanSelberg.Pl D.F, ∃ l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ),
    (∀ e ∈ l, (B.p : 𝓞 D.K) ∉ e.2.1.asIdeal ∧ ¬ PlaceLiesAbove e.2.1 u) ∧ SeparatesAboveOrigin 𝓕 l

def Kap [CanP] : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → Canon C.loci →
  ∀ (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x)
    (c' : Coef B) (hc : c.Ep ≤ c'.Ep) (𝔊' : Loci D c') (φ : RamanujanSelberg.G D.K D.N → ℂ) (𝓖 : FamilyThroughAnchor 𝔊' φ),
  ∃ κ : XX C ls hls →+* 𝓖.TT,
    (∀ s, κ (sX C ls hls s) = algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc) s)) ∧
    Function.Injective (κ.comp (sX C ls hls)) ∧
    (∀ w, (LimitHeckePolynomial₂ D c w).map (κ.comp (mkX C ls hls)) = 𝓖.FamilyHeckePolynomial w) ∧
    (∀ a : 𝓖.TT, ∃ u ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) κ, ∃ v ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) κ,
      v ≠ 0 ∧ v * a = u) ∧
    ∀ (A : F0 D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor C.loci φ0), Seed A c φ0 → Seed A c' φ →
      ∃ y : XX C ls hls →+* Ql B.p, y.comp (mkX C ls hls) = 𝓕.x0.comp 𝓕.π ∧ RingHom.ker κ ≤ RingHom.ker y

def Lev [CanP] : Prop := ∀ (B : Base) (D : Datum B) (c' : Coef B) (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S)
  (hq : ∀ i n, D.q i n ∉ S) (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥) (𝔊1 : Loci (D.lev S h hq nn hnn) c')
  (φ : RamanujanSelberg.G D.K D.N → ℂ) (𝓕1 : FamilyThroughAnchor 𝔊1 φ), D.SatisfiesStandingConditions → D.IsGal → D.S0p → (∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
  ∃ (𝔊2 : Loci D c') (𝓖 : FamilyThroughAnchor 𝔊2 φ) (e : 𝓕1.TT ≃+* 𝓖.TT),
    (∀ s : WeightDiamondIwasawaAlgebra D c', e (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c') 𝓕1.TT s) = algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT s) ∧
    ∀ w : ℕ → RamanujanSelberg.Pl D.K, (∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ S (w n)) → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓖.FamilyHeckePolynomial w

def Pol [CanP] : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) (H : Type) (C : Cx D c H) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
  (𝓕 : FamilyThroughAnchor C.loci φ0), Axis A 𝓕 → Seed A c φ0 → C.FamilyComplexHypotheses →
  ∀ (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)),
  (∀ e ∈ l, (B.p : 𝓞 D.K) ∉ e.2.1.asIdeal) → SeparatesAboveOrigin 𝓕 l →
  ∃ (𝒬 : Finset (Ideal (XX C ls hls))) (m : Ideal (XX C ls hls) → (WeightDiamondIwasawaAlgebra D c)[X]),
    (∀ Q ∈ 𝒬, Q.IsPrime) ∧
    (∀ Q : Ideal (XX C ls hls), Q.IsPrime → Q.comap (sX C ls hls) = ⊥ → Q ∈ 𝒬) ∧
    (∀ Q ∈ 𝒬, (m Q).Monic ∧ (m Q).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈ Q) ∧
    ∀ Q ∈ 𝒬, (∃ y : XX C ls hls →+* Ql B.p, y.comp (mkX C ls hls) = 𝓕.x0.comp 𝓕.π ∧ Q ≤ RingHom.ker y) →
      (derivative (∏ Q ∈ 𝒬, m Q)).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ Q ∧
      ∀ a, ∃ p q : (WeightDiamondIwasawaAlgebra D c)[X], q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ Q ∧
        q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) * a - p.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈ Q

def N_Sep : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → Sep
def N_Kap : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → Kap
def N_Lev : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → Lev
def N_Pol : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → Pol

def N_join : Prop := N_Kap → N_Lev → N_Pol → N_Sep → N_F12_3
end ArtinGalois.Fam.F12_three
