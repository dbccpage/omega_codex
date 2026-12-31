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

abbrev Datum.sub (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K) : Datum B :=
  { D with
    K := K1
    nK := ‹NumberField K1›
    hEK := le_sup_left.trans h
    hFK := le_sup_right.trans h
    q_splitsCompletely := fun i n P hP hq => (D.q_splitsCompletely i n P hP hq).trans (IntermediateField.fixingSubgroup_antitone h') }
def Sol (K1 K : Fld) : Prop := ∃ m, (derivedSeries (Gal K1) m).map (Gal K1).subtype ≤ Gal K
def F0.IsDescE (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (K1 : Fld) [NumberField K1] (φ1 : RamanujanSelberg.G K1 D.N → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ1 ∧ (∀ w : RamanujanSelberg.Pl K1, (B.p : 𝓞 K1) ∉ w.asIdeal → ArtinGalois.Aut.Unr w φ1) ∧
  ∀ᶠ w in cofinite, ∀ P f a, Lies P w → IsFrob K1 P f → RamanujanSelberg.Sat w φ1 a →
    B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det ∧
    hp B (a.map (· ^ (if A.ω f = 1 then 1 else 2))) =
      ((ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val ^ (if A.ω f = 1 then 1 else 2)).charpolyRev

def F0.IsDesc (A : F0 D) (K1 : Fld) [NumberField K1] (φ1 : RamanujanSelberg.G K1 D.N → ℂ) : Prop := A.IsDescE 1 K1 φ1

def DescendedOldformExists : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B) φ0, Seed A c φ0 →
  ∀ (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K), Sol K1 D.K →
    (D.sub K1 h h').SatisfiesStandingConditions ∧ (∃ φ1, A.IsDesc K1 φ1) ∧ ∀ φ1, A.IsDesc K1 φ1 →
      IsCuspidalBaseChange₃ φ1 φ0 ∧ ∃ χ : Arith (D.sub K1 h h'), χ.IsOrigin ∧ IsOld χ φ1

def SubfieldDescentAt {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (A : F0 D) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1)
    (h' : K1 ≤ D.K) : Prop := ∀ φ1, A.IsDesc K1 φ1 →
  (∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) →
  (∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) →
  ∀ 𝔊1 : Loci (D.sub K1 h h') c, Canon 𝔊1 →
  ∃ (T : Cmp (D.sub K1 h h') c) (x1 : T.A →+* Ql B.p), T.IsComp 𝔊1 ∧ (∃ χ, χ.IsOrigin ∧ T.IsPt χ x1 φ1) ∧
    (∀ (T' : Cmp (D.sub K1 h h') c) (x' : T'.A →+* Ql B.p), T'.IsComp 𝔊1 → (∃ χ, χ.IsOrigin ∧ T'.IsPt χ x' φ1) →
      RingHom.ker T'.π = RingHom.ker T.π) ∧
    (∀ w : RamanujanSelberg.Pl K1, (B.p : 𝓞 K1) ∉ w.asIdeal → Off (D.sub K1 h h') fun _ => w) ∧
    (IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra (D.sub K1 h h') c) T.A ∧
      Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h h') c) T.A) ∧
      (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x1 → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h h') c) Q) ∧
      ∀ t : T.A, (∀ (χ : Arith (D.sub K1 h h')) (x : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
        LimOf χ (x.comp T.π) Fs →
        (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h h').LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x t = 0) → t = 0) ∧
    (∃ e : 𝓕.A →+* T.A, Function.Injective e ∧ x1.comp e = 𝓕.x0 ∧
      (∀ s : WeightDiamondIwasawaAlgebra D c, e (algebraMap _ _ s) = algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h h') c) _ s) ∧
      (∀ (w' : ℕ → RamanujanSelberg.Pl D.K) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off D w' → (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) →
        PowRoots D.N f (T.H w) ((𝓕.H w').map e)) ∧
      ∃ g1 : T.A →+* Germ D c, ToGerm (D := D.sub K1 h h') x1 g1 ∧ ToGerm 𝓕.x0 (g1.comp e)) ∧
    ∀ (χ : Arith (D.sub K1 h h')) (x : T.A →+* Ql B.p), χ.IsOrigin → EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h h') c) T.A)) →
      ∃ S : RamanujanSelberg.RealIsobaricSum K1, S.rank = D.N ∧ ∀ w : RamanujanSelberg.Pl K1, (B.p : 𝓞 K1) ∉ w.asIdeal →
        ∃ a, S.HasIsobaricSatakeParameters w a ∧ (T.H fun _ => w).map x = hp B a
def SolubleDescentTheorem : Prop := AllF fun _ D c _ φ0 𝓕 => ∀ A : F0 D, Seed A c φ0 →
  ∀ (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K), Sol K1 D.K → SubfieldDescentAt 𝓕 A K1 h h'
end ArtinGalois.Fam
