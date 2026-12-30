import Mathlib

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical

def NonvanishingLocus₃ {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {w | MvPolynomial.eval w h ≠ 0}

def IntegralOverLocalizationAway {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {T : Type} (q : T → Fin n → ℂ) (f : T → ℂ) : Prop :=
  ∃ (d N : ℕ) (a : Fin d → MvPolynomial (Fin n) ℂ), ∀ t : T,
    f t ^ d + ∑ i : Fin d, (MvPolynomial.eval (q t) (a i) / MvPolynomial.eval (q t) h ^ N) * f t ^ (i : ℕ) = 0

def IntegralContinuousFunctions {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h) : Set (Y → ℂ) :=
  {f | Continuous f ∧ IntegralOverLocalizationAway h (fun y => (p y : Fin n → ℂ)) f}

def LocalizationAwayFunctions {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : Set (NonvanishingLocus₃ h → ℂ) :=
  {c | ∃ (a : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ w, c w = MvPolynomial.eval (w : Fin n → ℂ) a / MvPolynomial.eval (w : Fin n → ℂ) h ^ N}

end NonPolarizableAndCovers

end
