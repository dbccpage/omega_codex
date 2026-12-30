import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.LiftToCover
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {h s g n : ℕ} {R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))}
  {β : Aut (ProSurface h s)} {α : Aut (ProSurface g n)} {φ : Aut Tripod}

theorem exists_step_keepsLast (hs : 2 < 2 * h + s) (hβ : Extends β φ) : ∃ β', IsStep β β' ∧ KeepsLast β' := by
  obtain ⟨B, hB, rfl, -⟩ := hβ
  exact exists_keepsLast hs (hB s le_rfl)

theorem exists_two_steps (hs : 2 < 2 * h + s) (hβ : Extends β φ) : ∃ β₁ β₂ ψ, IsStep β β₁ ∧ KeepsLast β₁ ∧
    IsStep β₁ β₂ ∧ KeepsLast β₂ ∧ outer ψ = outer φ ∧ ∀ w, β₂ (tripod w) = tripod (ψ w) := by
  obtain ⟨t, m, e⟩ := (mapsCusp_iff (by omega)).1 ((hβ.value hs).1 1)
  obtain ⟨B, hB, rfl, hψ⟩ := hβ.congr (φ' := (inn t)⁻¹ * φ) rfl (by simp)
  refine ⟨_, _, _, hB s le_rfl, ?_, hB (s + 1) (by omega), mem_inertia.2 ⟨m, ?_⟩, by simp, hψ⟩
  · have mem (w) : hat fillLast (tripod w) ∈ inertia h (.last s) := by
      refine denseRange_η.induction_on w (isClosed_closure.preimage (f := fun w => hat fillLast (tripod w))
        (by fun_prop)) (mem_of_generators ((inertia h (.last s)).comap (((hat fillLast).comp tripod).1.comp η))
        (by simp) (by simp) fun i => ?_)
      have : η (c (.last s)) ∈ inertia h (.last s) := Cusps.self_mem _
      change hat fillLast (tripod (η (c i))) ∈ inertia h (.last s)
      fin_cases i <;> simp [tripod, Tripod.c_two, this]
    have := mem (((inn t)⁻¹ * φ) (η (c 0)))
    rw [← hψ, (hB (s + 1) (by omega)).fill_apply] at this
    simpa [tripod, KeepsLast] using this
  · simpa [tripod, e, mul_assoc] using (hψ (η (c 1))).symm

theorem isTower_update {A : ∀ N, Aut (ProSurface g N)} (hA : IsTower (n + 1) A) (hα : IsStep α (A (n + 1))) :
    IsTower n (update A n α) := fun N hN => by
  obtain rfl | hN := hN.eq_or_lt
  · simpa
  · rw [update_of_ne hN.ne', update_of_ne (by omega)]
    exact hA N hN

namespace IsPointedCover
variable (hR : IsPointedCover R) (hs : 2 < 2 * h + s) (hn : 2 < 2 * g + n) (H : Induces (base R) β α)
  (hβ : Extends β φ)
include hR

theorem tripod_mem (w) : (tripod w, tripod w) ∈ completed (Covers.succ R) := by
  have h₀ := mem_completed hR.castSucc_mem_succ
  have h₁ := mem_completed (last_mem_succ (R := R))
  refine denseRange_η.induction_on w isClosed_completed (mem_of_generators
    ((completed (Covers.succ R)).comap ((tripod.1.prod tripod.1).comp η)) (by simp) (by simp) fun i => ?_)
  change (tripod (η (c i)), tripod (η (c i))) ∈ completed (Covers.succ R)
  fin_cases i
  · simpa [tripod]
  · simpa [tripod]
  · simpa [tripod, Tripod.c_two] using inv_mem (mul_mem h₀ h₁)

include hs hn H hβ

theorem exists_isTower : ∃ A, IsTower n A ∧ A n = α := by
  refine (exists_tower (fun N α => ∃ (s : ℕ) (R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (N + 1))) (β : _),
    IsPointedCover R ∧ 2 < 2 * h + s ∧ Induces (base R) β α ∧ Extends β φ) ⟨s, R, β, hR, hs, H, hβ⟩ ?_).imp
    fun _ h => ⟨h.1, h.2.1⟩
  rintro N hN α ⟨s, R, β, hR, hs, H, hβ⟩
  obtain ⟨β', hβ', hl⟩ := exists_step_keepsLast hs hβ
  obtain ⟨α', H', hα'⟩ := hR.exists_isStep hs (by omega) H hβ' hl
  exact ⟨α', ⟨_, _, β', hR.succ, by omega, by rwa [base_succ], hβ.step hs hβ'⟩, hα'⟩

theorem extends_of_induces : Extends α φ := by
  obtain ⟨β₁, β₂, ψ, h₁, l₁, h₂, l₂, hψ, e⟩ := exists_two_steps hs hβ
  obtain ⟨α₁, H₁, s₁⟩ := hR.exists_isStep hs hn H h₁ l₁
  obtain ⟨α₂, H₂, s₂⟩ := hR.succ.exists_isStep (α := α₁) (by omega) (by omega) (by rwa [base_succ]) h₂ l₂
  obtain ⟨A, hA, rfl⟩ := hR.succ.succ.exists_isTower (α := α₂) (by omega) (by omega) (by rwa [base_succ])
    ((hβ.step hs h₁).step (by omega) h₂)
  refine Extends.congr (α := α) ⟨_, isTower_update (α := α) (isTower_update hA s₂) (by simpa), by simp, fun w => ?_⟩
    rfl hψ.symm
  simpa using H₂.apply_eq hR.succ.toIsGraph (hR.tripod_mem w) (e w ▸ hR.tripod_mem (ψ w))

end IsPointedCover

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
