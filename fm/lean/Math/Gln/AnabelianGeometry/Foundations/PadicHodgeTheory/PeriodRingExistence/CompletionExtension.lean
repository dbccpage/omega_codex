import Mathlib

noncomputable section
open Classical UniformSpace

namespace PadicSections.G.UltrametricCompletionExtension

variable {R0 : Type} [NormedCommRing R0]

theorem ultra (hu : ∀ x y : R0, ‖x + y‖ ≤ max ‖x‖ ‖y‖) : IsUltrametricDist (Completion R0) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b => rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]; exact hu a b

theorem near (hu : ∀ x y : R0, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (y : Completion R0) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : R0, ‖y - x‖ < ε := by
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y hε
  exact ⟨x, by rw [← dist_eq_norm]; exact hx⟩

theorem norm_eq_near (hu : ∀ x y : R0, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {y : Completion R0} (hy : y ≠ 0) :
    ∃ x : R0, ‖(x : Completion R0)‖ = ‖y‖ := by
  haveI := ultra hu
  obtain ⟨x, hx⟩ := near hu y ‖y‖ (norm_pos_iff.mpr hy)
  refine ⟨x, le_antisymm ?_ ?_⟩
  · have : (x : Completion R0) = (x - y) + y := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_sub_rev]; exact hx.le
  · have h1 : y = (y - x) + x := by ring
    have h2 := IsUltrametricDist.norm_add_le_max (y - x) (x : Completion R0)
    rw [← h1] at h2
    rcases le_max_iff.mp h2 with h3 | h3
    · exact absurd hx (not_lt.mpr h3)
    · exact h3

theorem cont_of_le (G : R0 →+* R0) (hG : ∀ y, ‖G y‖ ≤ ‖y‖) : Continuous G :=
  AddMonoidHomClass.continuous_of_bound G 1 (fun y => by rw [one_mul]; exact hG y)

theorem cont_of_le' {S : Type} [NormedCommRing S] (G : R0 →+* S) (hG : ∀ y, ‖G y‖ ≤ ‖y‖) : Continuous G :=
  AddMonoidHomClass.continuous_of_bound G 1 (fun y => by rw [one_mul]; exact hG y)

theorem map_coe' (G : R0 →+* R0) (hG : Continuous G) (x : R0) :
    Completion.mapRingHom G hG (x : Completion R0) = (G x : Completion R0) := by
  rw [Completion.mapRingHom_apply]
  exact Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous (f := (G : R0 →+ R0)) hG) x

theorem cont_of_le'' {S : Type} [NormedField S] (θ : R0 →+* S) (hθ : ∀ y, ‖θ y‖ ≤ ‖y‖) : Continuous θ :=
  AddMonoidHomClass.continuous_of_bound θ 1 (fun y => by rw [one_mul]; exact hθ y)

theorem ext_le {S : Type} [NormedField S] [CompleteSpace S] (θ : R0 →+* S) (hθ : ∀ y, ‖θ y‖ ≤ ‖y‖)
    (y : Completion R0) : ‖Completion.extensionHom θ (cont_of_le'' θ hθ) y‖ ≤ ‖y‖ := by
  induction y using Completion.induction_on with
  | hp => exact isClosed_le (Completion.continuous_extension.norm) continuous_norm
  | ih a => rw [Completion.extensionHom_coe, Completion.norm_coe]; exact hθ a

end PadicSections.G.UltrametricCompletionExtension
