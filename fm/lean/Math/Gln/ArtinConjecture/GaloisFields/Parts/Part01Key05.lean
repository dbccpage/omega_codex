import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key04
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] {L : Type} {P : L → ℝ → G}

theorem derl_const_mul {φ : G → ℂ} (hs : IsSmoothAlongFlows P φ) (c : ℂ) (l : List L) :
    iteratedFlowDeriv P l (fun y => c * φ y) = fun y => c * iteratedFlowDeriv P l φ y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dr P a (iteratedFlowDeriv P l (fun y => c * φ y)) = fun y => c * dr P a (iteratedFlowDeriv P l φ) y
    rw [ih]
    funext y
    exact deriv_const_mul c ((hs l).2 a y)

theorem aSmo_const_mul {φ : G → ℂ} (hs : IsSmoothAlongFlows P φ) (c : ℂ) : IsSmoothAlongFlows P (fun y => c * φ y) := by
  intro l
  rw [derl_const_mul hs c l]
  exact ⟨continuous_const.mul (hs l).1, fun a y => ((hs l).2 a y).const_mul c⟩

theorem derl_add_of_aSmo {φ ψ : G → ℂ} (hs : IsSmoothAlongFlows P φ) (ht : IsSmoothAlongFlows P ψ) (l : List L) :
    iteratedFlowDeriv P l (fun y => φ y + ψ y) = fun y => iteratedFlowDeriv P l φ y + iteratedFlowDeriv P l ψ y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dr P a (iteratedFlowDeriv P l (fun y => φ y + ψ y)) = fun y => dr P a (iteratedFlowDeriv P l φ) y + dr P a (iteratedFlowDeriv P l ψ) y
    rw [ih]
    funext y
    exact deriv_add ((hs l).2 a y) ((ht l).2 a y)

theorem isSmoothAlongFlows_add {φ ψ : G → ℂ} (hs : IsSmoothAlongFlows P φ) (ht : IsSmoothAlongFlows P ψ) : IsSmoothAlongFlows P (fun y => φ y + ψ y) := by
  intro l
  rw [derl_add_of_aSmo hs ht l]
  exact ⟨(hs l).1.add (ht l).1, fun a y => ((hs l).2 a y).add ((ht l).2 a y)⟩

theorem derl_zero_eq_zero (l : List L) : iteratedFlowDeriv P l (fun _ : G => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dr P a (iteratedFlowDeriv P l (fun _ : G => (0 : ℂ))) = fun _ => 0
    rw [ih]
    funext y
    simp [dr]

theorem isSmoothAlongFlows_zero : IsSmoothAlongFlows P (fun _ : G => (0 : ℂ)) := by
  intro l
  rw [derl_zero_eq_zero l]
  exact ⟨continuous_const, fun a y => differentiableAt_const _⟩

theorem isSmoothAlongFlows_sum {ι : Type} (s : Finset ι) {φ : ι → G → ℂ} (hs : ∀ j, IsSmoothAlongFlows P (φ j)) :
    IsSmoothAlongFlows P (fun y => ∑ j ∈ s, φ j y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isSmoothAlongFlows_zero (P := P))
  | insert j s hj ih =>
    have := isSmoothAlongFlows_add (hs j) ih
    have e : (fun y => ∑ j ∈ insert j s, φ j y) = fun y => φ j y + ∑ j ∈ s, φ j y := by
      funext y; simp [Finset.sum_insert hj]
    rw [e]; exact this

theorem derl_star_of_aSmo {φ : G → ℂ} (hs : IsSmoothAlongFlows P φ) (l : List L) :
    iteratedFlowDeriv P l (fun y => star (φ y)) = fun y => star (iteratedFlowDeriv P l φ y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dr P a (iteratedFlowDeriv P l (fun y => star (φ y))) = fun y => star (dr P a (iteratedFlowDeriv P l φ) y)
    rw [ih]
    funext y
    exact ((hs l).2 a y).hasDerivAt.star.deriv

theorem isSmoothAlongFlows_star {φ : G → ℂ} (hs : IsSmoothAlongFlows P φ) : IsSmoothAlongFlows P (fun y => star (φ y)) := by
  intro l
  rw [derl_star_of_aSmo hs l]
  exact ⟨(hs l).1.star, fun a y => ((hs l).2 a y).hasDerivAt.star.differentiableAt⟩

theorem cpt_sum {ι : Type} (s : Finset ι) {φ : ι → G → ℂ} (hs : ∀ j, HasCompactSupport (φ j)) :
    HasCompactSupport (fun y => ∑ j ∈ s, φ j y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert j s hj ih =>
    have := (hs j).add ih
    have e : (fun y => ∑ j ∈ insert j s, φ j y) = φ j + fun y => ∑ j ∈ s, φ j y := by
      funext y; simp [Finset.sum_insert hj]
    rw [e]; exact this

end ArtinGaloisProofs.BoundedMeasurableKey
