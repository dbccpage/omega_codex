import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.OneFormCoordinates

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def closedFormMatrixHypotheses {HH : Type} [Field HH] {d : ℕ} (D : Fin (d + 1) → Derivation ℤ HH HH)
    (θ : Fin (d + 1) → HH) (E : Fin (d + 1) → Fin (d + 1) → HH) : Prop :=
  (∀ j k l, D l (E j k) = D k (E j l)) ∧
  (∀ k, ∑ j, θ j * E j k = 0) ∧
  (∀ i j k l, E i k * E j l = E i l * E j k) ∧
  (∃ j k, E j k ≠ 0)

def rankOneFormConclusion {HH : Type} [Field HH] {d : ℕ} (D : Fin (d + 1) → Derivation ℤ HH HH)
    (θ : Fin (d + 1) → HH) (E : Fin (d + 1) → Fin (d + 1) → HH) (ρ : HH)
    (y : Fin (d + 1) → HH) : Prop :=
  ρ ≠ 0 ∧ (∀ j k, E j k = ρ * y j * y k) ∧ y ≠ 0 ∧
    ∑ j, θ j * y j = 0 ∧
    (∀ j k l, D l (E j k) = D k (E j l)) ∧
    (∀ j k l n, y n ≠ 0 → D l (y j / y n) * y k = D k (y j / y n) * y l)

def closedFormRankOneTheorem : Prop :=
  ∀ (HH : Type) [Field HH] (d : ℕ) (D : Fin (d + 1) → Derivation ℤ HH HH)
    (θ : Fin (d + 1) → HH) (E : Fin (d + 1) → Fin (d + 1) → HH),
    (∀ j k, D k (θ j) = if j = k then 1 else 0) →
    closedFormMatrixHypotheses D θ E → ∃ (ρ : HH) (y : Fin (d + 1) → HH), rankOneFormConclusion D θ E ρ y

def rankOneDataOfClosedForms : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
    (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) →
    (∀ i, (∀ j k, E i j k = 0) ∨ closedFormMatrixHypotheses D' (extensionVar K d HH) (E i)) →
    (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) →
    (∀ c, x c ≠ 0) →
    (∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) →
    ∃ (yv : I → Fin (d + 1) → HH) (ρ : I → HH), rawFormCoeffData K d HH D' m E yv ρ x

end AbsoluteGrothendieck.GaussFields.OneFormCoordinates
