import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory

variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem coeff_monomial_eq_single (ν : Fin (r + 1) → ℤ) : C.co (mo C ν) = fun j => Pi.single (ν j) 1 := by
  have hex : ∃ x, C.co x = fun j => Pi.single (ν j) (1 : S) := by
    rw [C.rg]
    refine ⟨⟨max ‖(1 : S)‖ 0, fun j i => ?_⟩, fun j => ?_⟩
    · by_cases h : i = ν j
      · subst h; simp
      · simp [Pi.single_apply, h]
    · apply tendsto_const_nhds.congr'
      rw [EventuallyEq, eventually_atBot]
      exact ⟨ν j - 1, fun i hi => by
        have : i ≠ ν j := by omega
        simp [Pi.single_apply, this]⟩
  unfold mo Lr.of
  exact epsilon_spec hex

theorem coeff_mul_of_coeff_eq_single [T2Space S] {u : K} {j : Fin (r + 1)} {s : ℤ} (hu : C.co u j = Pi.single s 1) (y : K) (n : ℤ) :
    C.co (y * u) j n = C.co y j (n - s) := by
  have h1 := C.mu y u j n
  have h2 : HasSum (fun i => C.co y j i * C.co u j (n - i)) (C.co y j (n - s)) := by
    have := hasSum_single (f := fun i => C.co y j i * C.co u j (n - i)) (n - s) (fun i hi => by
      rw [hu]
      have : n - i ≠ s := by omega
      simp [Pi.single_apply, this])
    convert this using 1
    rw [hu]; simp
  exact h1.unique h2

end PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
