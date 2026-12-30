import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

def F2 : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h),
  IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Finite) → ∀ (b b' : Y → ℂ), b ∈ IntegralContinuousFunctions h p → b' ∈ IntegralContinuousFunctions h p →
  ∀ D D' : MvPolynomial (Fin n) ℂ, D ≠ 0 → IsRelPrime D D' →
  (∀ y, eval (p y : Fin n → ℂ) D' * b y = eval (p y : Fin n → ℂ) D * b' y) →
  ∃ γ ∈ IntegralContinuousFunctions h p, ∀ y, b y = eval (p y : Fin n → ℂ) D * γ y

end NonPolarizableAndCovers

namespace NonPolarizableAndCovers
open MvPolynomial

def FibreDiscriminant {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (f : Y → ℂ) (x : NonvanishingLocus₃ h) : ℂ :=
  ((hfin x).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod.discr

def HasDisc {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (f : Y → ℂ) (D : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ N : ℕ, ∀ x : NonvanishingLocus₃ h, FibreDiscriminant p hfin f x = eval (x : Fin n → ℂ) D / eval (x : Fin n → ℂ) h ^ N

def F1 : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
  (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite), Nonempty Y →
  ∃ f ∈ IntegralContinuousFunctions h p, ∃ f' ∈ IntegralContinuousFunctions h p, ∃ D D' : MvPolynomial (Fin n) ℂ,
    HasDisc p hfin f D ∧ HasDisc p hfin f' D' ∧ D ≠ 0 ∧ D' ≠ 0 ∧ IsRelPrime D D'

def FibreSeparationCompletion : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
  (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f f' : Y → ℂ) (D D' : MvPolynomial (Fin n) ℂ),
  f ∈ IntegralContinuousFunctions h p → f' ∈ IntegralContinuousFunctions h p → HasDisc p hfin f D → HasDisc p hfin f' D' → D ≠ 0 → D' ≠ 0 → IsRelPrime D D' →
  ∀ x : NonvanishingLocus₃ h, ∀ e : Y → ℂ, ∃ b ∈ IntegralContinuousFunctions h p, ∀ y, (p y : Fin n → ℂ) = (x : Fin n → ℂ) → b y = e y

end NonPolarizableAndCovers

namespace NonPolarizableAndCovers

def P9b : Prop := ∀ {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ), (∀ i, Continuous (r i)) → ∀ σ0 : Fin m → ℂ,
  Function.Injective (fun i => r i σ0) → (∀ i, r i σ0 ≠ 0) →
  ∃ N ∈ nhds σ0, Convex ℝ N ∧ ∃ Ψ : {q : (Fin m → ℂ) × ℂ // q.1 ∈ N ∧ ∀ i, q.2 ≠ r i q.1} ≃ₜ
      (N × {z : ℂ // ∀ i, z ≠ r i σ0}),
    (∀ q, ((Ψ q).1 : Fin m → ℂ) = q.1.1) ∧ ∀ q, q.1.2 = 0 → ((Ψ q).2 : ℂ) = 0

def P9c : Prop := ∀ {m : ℕ} {F Yt W : Type} [TopologicalSpace F] [TopologicalSpace Yt] [TopologicalSpace W]
  (N : Set (Fin m → ℂ)) (q : Yt → N × F) (π : W → N × F), IsCoveringMap q → IsCoveringMap π → Convex ℝ N →
  ∀ (σ1 : N) (φ1 : {y : Yt // (q y).1 = σ1} → W), Continuous φ1 → (∀ y, π (φ1 y) = q y.1) →
  ∃ Φ : Yt → W, Continuous Φ ∧ (∀ y, π (Φ y) = q y) ∧ ∀ y, Φ y.1 = φ1 y

end NonPolarizableAndCovers
