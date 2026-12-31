import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BernsteinBlockIdempotent
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def BernLocK : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (k : ℕ),
    (∀ g u u', u ∈ Ucg (D := D) w → u' ∈ Ucg (D := D) w → e (u * g * u') = e g) ∧
    (∃ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) ∧ ∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) ∧
    (∀ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) → (∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
      (∀ y, ∑ x ∈ R, e x * e (x⁻¹ * y) = (B.p : c.O) ^ k * e y) ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w),
        ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v = B.iC (if SameInertialClass w φ φ0 then (B.p : Ql B.p) ^ k else 0) • v) ∧
    ∀ y, e y ≠ 0 → y ∈ IntegralGeneralLinear₃ D w
def BernsteinLocalOfCompactSupport : Prop := BernLocK → BernLocW
end ArtinGalois.Fam
