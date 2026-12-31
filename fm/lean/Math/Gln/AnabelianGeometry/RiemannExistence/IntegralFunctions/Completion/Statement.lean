import Gln.AnabelianGeometry.RiemannExistence.DivisionStatements

noncomputable section

namespace NonPolarizableAndCovers
open MvPolynomial

def TaylorApproxAlongSection : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h),
  IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Finite) → ∀ b ∈ IntegralContinuousFunctions h p, ∀ (x : NonvanishingLocus₃ h) (V : Set (Fin n → ℂ)) (s : (Fin n → ℂ) → Y),
  IsOpen V → (x : Fin n → ℂ) ∈ V → ContinuousOn s V → (∀ w ∈ V, (p (s w) : Fin n → ℂ) = w) →
  ∀ N : ℕ, ∃ P : MvPolynomial (Fin n) ℂ, ∃ C r : ℝ, 0 < r ∧
    ∀ w ∈ Metric.ball (x : Fin n → ℂ) r, ‖b (s w) - eval w P‖ ≤ C * ‖w - (x : Fin n → ℂ)‖ ^ N

def VanishingOrderMemIdealPow : Prop := ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (N : ℕ) (C r : ℝ), 0 < r →
  (∀ w ∈ Metric.ball x r, ‖eval w P‖ ≤ C * ‖w - x‖ ^ N) → P ∈ (RingHom.ker (eval x)) ^ N

def ArtinReesFibreSeparation : Prop := TaylorApproxAlongSection → VanishingOrderMemIdealPow → F2 → FibreSeparationCompletion

theorem fibreSeparationCompletion_of (ha : TaylorApproxAlongSection) (hb : VanishingOrderMemIdealPow) (h2 : F2) (hc : ArtinReesFibreSeparation) : FibreSeparationCompletion := hc ha hb h2

end NonPolarizableAndCovers

end
