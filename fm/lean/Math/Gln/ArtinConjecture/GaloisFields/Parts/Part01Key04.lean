import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key03
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set

noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] {L : Type} (P : L → ℝ → G)

def dr (a : L) (ψ : G → ℂ) (y : G) : ℂ := deriv (fun t => ψ (y * P a t)) 0

def iteratedFlowDeriv (l : List L) (ψ : G → ℂ) : G → ℂ := l.foldr (fun a f => dr P a f) ψ

def IsSmoothAlongFlows (ψ : G → ℂ) : Prop := ∀ l : List L, Continuous (iteratedFlowDeriv P l ψ) ∧
  ∀ a y, DifferentiableAt ℝ (fun t => iteratedFlowDeriv P l ψ (y * P a t)) 0

variable {P}

theorem tsupport_derl_subset (hP : ∀ a, Continuous (P a)) (hP0 : ∀ a, P a 0 = 1) (ψ : G → ℂ) (l : List L) :
    tsupport (iteratedFlowDeriv P l ψ) ⊆ tsupport ψ := by
  induction l with
  | nil => exact subset_rfl
  | cons a l ih => exact (tsupport_deriv (ψ := iteratedFlowDeriv P l ψ) (hP a) (hP0 a)).trans ih

theorem hasCompactSupport_derl (hP : ∀ a, Continuous (P a)) (hP0 : ∀ a, P a 0 = 1) {ψ : G → ℂ} (hc : HasCompactSupport ψ)
    (l : List L) : HasCompactSupport (iteratedFlowDeriv P l ψ) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (tsupport_derl_subset hP hP0 ψ l)

theorem derl_cv_eq_cv_derl {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e ψ : G → ℂ} (he : LocallyIntegrable e μ)
    (hP : ∀ a, Continuous (P a)) (hPm : ∀ a s t, P a (s + t) = P a s * P a t) (hs : IsSmoothAlongFlows P ψ)
    (hc : HasCompactSupport ψ) (l : List L) : iteratedFlowDeriv P l (cv μ e ψ) = cv μ e (iteratedFlowDeriv P l ψ) := by
  have hP0 : ∀ a, P a 0 = 1 := fun a => p_zero (hPm a)
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dr P a (iteratedFlowDeriv P l (cv μ e ψ)) = cv μ e (dr P a (iteratedFlowDeriv P l ψ))
    rw [ih]
    funext g
    have hd : ∀ y, HasDerivAt (fun t => iteratedFlowDeriv P l ψ (y * P a t)) (dr P a (iteratedFlowDeriv P l ψ) y) 0 :=
      fun y => ((hs l).2 a y).hasDerivAt
    exact (hasDerivAt_convolution_along_flow he (hs l).1 (hasCompactSupport_derl hP hP0 hc l) (hs (a :: l)).1 (hasCompactSupport_derl hP hP0 hc (a :: l)) (hP a)
      (hPm a) hd g).deriv

theorem aSmo_cv_of_hasCompactSupport {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e ψ : G → ℂ} (he : LocallyIntegrable e μ)
    (hP : ∀ a, Continuous (P a)) (hPm : ∀ a s t, P a (s + t) = P a s * P a t) (hs : IsSmoothAlongFlows P ψ)
    (hc : HasCompactSupport ψ) : IsSmoothAlongFlows P (cv μ e ψ) := by
  have hP0 : ∀ a, P a 0 = 1 := fun a => p_zero (hPm a)
  intro l
  rw [derl_cv_eq_cv_derl he hP hPm hs hc l]
  refine ⟨continuous_convolution_of_locallyIntegrable he (hs l).1 (hasCompactSupport_derl hP hP0 hc l), fun a y => ?_⟩
  have hd : ∀ y, HasDerivAt (fun t => iteratedFlowDeriv P l ψ (y * P a t)) (dr P a (iteratedFlowDeriv P l ψ) y) 0 :=
    fun y => ((hs l).2 a y).hasDerivAt
  exact (hasDerivAt_convolution_along_flow he (hs l).1 (hasCompactSupport_derl hP hP0 hc l) (hs (a :: l)).1 (hasCompactSupport_derl hP hP0 hc (a :: l)) (hP a)
      (hPm a) hd y).differentiableAt

end ArtinGaloisProofs.BoundedMeasurableKey
