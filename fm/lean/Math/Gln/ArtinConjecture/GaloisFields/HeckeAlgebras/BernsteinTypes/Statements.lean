import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BiinvariantBlockIdempotent
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BernsteinBlockIdempotent
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def BernTypeW : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (k : ℕ),
    (∀ g u u', u ∈ Ucg (D := D) w → u' ∈ Ucg (D := D) w → e (u * g * u') = e g) ∧
    (∃ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) ∧ ∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) ∧
    (∀ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) → (∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
      (∀ y, ∑ x ∈ R, e x * e (x⁻¹ * y) = (B.p : c.O) ^ k * e y) ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
        (¬ SameInertialClass w φ φ0 → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w), ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v = 0) ∧
        (SameInertialClass w φ φ0 → FixedVectorsOfSet σ (Ucg (D := D) w) ≠ ⊥ →
          ∃ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w), ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v ≠ 0)) ∧
    ∀ g : FiniteAdelicGL₁₁ D, (∀ w', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) → (∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') →
      ∀ x ∈ DescendedBasicLattice c W0, (((e (atW D w g) : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g)) x ∈ DescendedBasicLattice c W0

section bt
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}
def ActsNontriviallyOnFixed (hh : RamifiedHeckeFunction D c W0) (w : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) : Prop :=
  ∀ Rs, Reps hh Rs → ∃ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w),
    ∑ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • σ.π (atW D w x) v ≠ 0
end bt

def BernLocInT : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
    ∃ (hh : RamifiedHeckeFunction D c W0) (k : ℕ), ConvSq hh k ∧ IsSupportedAtPlace₂ hh w ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
        (SameInertialClass w φ φ0 → FixedVectorsOfSet σ (Ucg (D := D) w) ≠ ⊥ → ActsNontriviallyOnFixed hh w σ) ∧ (¬ SameInertialClass w φ φ0 → ActsByH hh w σ 0)

def BernsteinLocalOfType : Prop := BernTypeW → BernLocInT

def HeckeLocalNonzero : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ (hh : RamifiedHeckeFunction D c W0), IsSupportedAtPlace₂ hh w →
        ∀ σ, ArtinGalois.Aut.Loc w φ σ → (∃ z ∈ UnitPartEigenspace o D.β, z ≠ 0) →
          FixedVectorsOfSet σ (Ucg (D := D) w) ≠ ⊥ ∧ (ActsNontriviallyOnFixed hh w σ → ∃ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh)) z ≠ 0)

def H0_bern_N3 : Prop := LiftIn → MuZero → FormDim → SpecializedCohomologyLowDegrees → CmpHIn → BernLocInT → FormPartLocalHeckeAction → HeckeLocalNonzero → H0_bern
end ArtinGalois.Fam
