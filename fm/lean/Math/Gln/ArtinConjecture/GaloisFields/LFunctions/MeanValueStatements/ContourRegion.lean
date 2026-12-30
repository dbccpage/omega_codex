import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.BadPairingLineShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def StripLineRegion {h : ℕ} (A : Finset (Fin h)) (a b : ℝ) : Set (Fin h → ℂ) :=
  {z | ∀ k, if k ∈ A then a ≤ (z k).re ∧ (z k).re ≤ b else (z k).re = b}

def ln {h : ℕ} (b : ℝ) (t : Fin h → ℝ) : Fin h → ℂ := fun k => (b : ℂ) + t k * I

def TwoBlockContourShift : Prop := ∀ (h d r : ℕ) (C : ℝ), 0 ≤ C → C + 2 ≤ r → ∃ K : ℝ, ∀ (vdm : Bool) (a b Bd j : ℝ) (p p' : ℂ[X])
  (η η' : Fin h → ℝ → ℂ) (F : (Fin h → ℂ) → (Fin h → ℂ) → ℂ)
  (G : Finset (Fin h) → Finset (Fin h) → (Fin h → ℂ) → (Fin h → ℂ) → ℂ),
  (vdm = false → d = 0) → 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ j → p.Monic → p.natDegree = d → p'.Monic → p'.natDegree = d →
  (∀ k, Test h r 1 (η k) ∧ Test h r 1 (η' k)) →
  (∀ A A', ContinuousOn (fun z : (Fin h → ℂ) × (Fin h → ℂ) => G A A' z.1 z.2) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) ∧
    (∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion A' a b,
      ‖G A A' z z'‖ ≤ Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖z' k‖) ^ C) ∧
    (∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion A' a b,
      (∀ k ∈ A, DifferentiableOn ℂ (fun w => G A A' (Function.update z k w) z') {w | a < w.re ∧ w.re < b}) ∧
      ∀ k ∈ A', DifferentiableOn ℂ (fun w => G A A' z (Function.update z' k w)) {w | a < w.re ∧ w.re < b}) ∧
    (∀ z z' : Fin h → ℂ, (∀ k, (z k).re = b) → (∀ k, (z' k).re = b) →
      G A ∅ z z' = F z z' * ∏ k ∈ A, p.eval (exp (z k))) ∧
    ∀ z ∈ StripLineRegion A a b, ∀ z' : Fin h → ℂ, (∀ k, (z' k).re = b) →
      G A A' z z' = G A ∅ z z' * ∏ k ∈ A', p'.eval (exp (z' k))) →
  ‖∫ t : (Fin h → ℝ) × (Fin h → ℝ), (A9.kz vdm η 0 (ln b t.1) * ∏ k, exp (j * ln b t.1 k)) *
      (A9.kz vdm η' 0 (ln b t.2) * ∏ k, exp (j * ln b t.2 k)) * F (ln b t.1) (ln b t.2)‖ ≤
    K * Bd * Real.exp (2 * (a * j * h + (b - a) * j * d))

end ArtinGalois.BadPairingLineShift
