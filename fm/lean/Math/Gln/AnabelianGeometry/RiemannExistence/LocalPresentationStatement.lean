import Gln.AnabelianGeometry.RiemannExistence.PrimitiveElementStatements

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

def A7P : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (_hp : IsCoveringMap p) (_hfin : ∀ x, (p ⁻¹' {x}).Finite) (_hh : h ≠ 0) (x : NonvanishingLocus₃ h) (b : Y → ℂ) (_hb : b ∈ IntegralContinuousFunctions h p)
    (_hinj : ∀ y y' : Y, (p y : Fin _ → ℂ) = (x : Fin n → ℂ) → (p y' : Fin _ → ℂ) = (x : Fin n → ℂ) → b y = b y' → y = y'),
    ∃ g : MvPolynomial (Fin n) ℂ, eval (x : Fin n → ℂ) g ≠ 0 ∧
      (∀ f ∈ IntegralContinuousFunctions h p, ∃ (d : ℕ) (c : Fin d → MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ y, eval (p y : Fin n → ℂ) g ≠ 0 →
        f y = ∑ j : Fin d, eval (p y : Fin n → ℂ) (c j) / eval (p y : Fin n → ℂ) (g * h) ^ N * b y ^ (j : ℕ)) ∧
      (∀ y y' : Y, eval (p y : Fin n → ℂ) g ≠ 0 → p y = p y' → b y = b y' → y = y') ∧
      IsOpenMap (Set.rangeFactorization
        (fun y : {y : Y // eval (p y : Fin n → ℂ) g ≠ 0} => ((p y.1 : Fin n → ℂ), b y.1)))

def LocalPresentationReduction : Prop := A4P → A7P

end NonPolarizableAndCovers

end
