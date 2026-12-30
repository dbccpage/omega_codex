import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Defs

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing
open Filter Topology
noncomputable section

section
variable {M : Type} [One M] {m : ℕ} {a : Fin m → ℂ}
theorem jump_eq_of_mem_halfLine (ha : Function.Injective fun i : Fin m => (a i).re) (g : Fin m → M) {u : ℂ} {i : Fin m}
    (h1 : u.re = (a i).re) (h2 : u.im < (a i).im) : jmp a g u = g i := by
  have h : ∃ i : Fin m, u.re = (a i).re ∧ u.im < (a i).im := ⟨i, h1, h2⟩
  unfold jmp
  rw [dif_pos h]
  congr 1
  exact ha (h.choose_spec.1.symm.trans h1)
theorem jump_eq_one_of_notMem_halfLines (g : Fin m → M) {u : ℂ} (h : ∀ i : Fin m, ¬ (u.re = (a i).re ∧ u.im < (a i).im)) : jmp a g u = 1 := by
  unfold jmp
  rw [dif_neg (not_exists.2 h)]
end

theorem jump_map₂ {G E : Type} [Monoid G] [Monoid E] (φ : G →* E) {m : ℕ} (a : Fin m → ℂ) (g : Fin m → G) (u : ℂ) :
    jmp a (fun i : Fin m => φ (g i)) u = φ (jmp a g u) := by
  unfold jmp
  split_ifs
  · rfl
  · exact (map_one φ).symm

variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

theorem secAt_one {F : ℂ → E} {u0 : ℂ} : SecAt 1 F u0 ↔ AnalyticAt ℂ F u0 := by
  unfold SecAt
  simp only [mul_one, ite_self]

theorem SecAt.congr {J : E} {F F' : ℂ → E} {u0 : ℂ} (h : SecAt J F u0) (e : F =ᶠ[𝓝 u0] F') : SecAt J F' u0 := by
  unfold SecAt at h ⊢
  refine h.congr ?_
  filter_upwards [e] with u hu
  rw [hu]

theorem SecAt.mul_left {J : E} {F H : ℂ → E} {u0 : ℂ} (h : SecAt J F u0) (hH : AnalyticAt ℂ H u0) :
    SecAt J (fun u : ℂ => H u * F u) u0 := by
  unfold SecAt at h ⊢
  refine (hH.mul h).congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.mul_apply]
  split_ifs
  · rfl
  · rw [mul_assoc]

theorem SecAt.quo [CompleteSpace E] {J : E} {F F' : ℂ → E} {u0 : ℂ} (h : SecAt J F u0) (h' : SecAt J F' u0)
    (hJ : IsUnit J) (hu : ∀ᶠ u in 𝓝 u0, IsUnit (F' u)) : AnalyticAt ℂ (fun u : ℂ => F u * Ring.inverse (F' u)) u0 := by
  unfold SecAt at h h'
  obtain ⟨v, hv⟩ := hu.self_of_nhds
  have hi : AnalyticAt ℂ (fun u : ℂ => Ring.inverse (if u.re ≤ u0.re then F' u else F' u * J)) u0 := by
    refine AnalyticAt.comp_of_eq (g := Ring.inverse) (analyticAt_inverse v) h' ?_
    simp [hv]
  refine (h.mul hi).congr ?_
  filter_upwards [hu] with u hu'
  simp only [Pi.mul_apply]
  split_ifs
  · rfl
  · obtain ⟨w, hw⟩ := hu'
    obtain ⟨j, rfl⟩ := hJ
    rw [← hw, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul, mul_assoc,
      Units.mul_inv_cancel_left]

theorem SecAt.bdd {J : E} {F : ℂ → E} {u0 : ℂ} (h : SecAt J F u0) (hJ : IsUnit J) :
    ∃ C : ℝ, ∀ᶠ u in 𝓝 u0, ‖F u‖ ≤ C := by
  unfold SecAt at h
  obtain ⟨j, rfl⟩ := hJ
  set T : ℂ → E := fun u : ℂ => if u.re ≤ u0.re then F u else F u * (j : E) with hT
  have hb : ∀ᶠ u in 𝓝 u0, ‖T u‖ < ‖T u0‖ + 1 :=
    h.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖T u0‖ + 1) * (1 + ‖((j⁻¹ : Eˣ) : E)‖), ?_⟩
  filter_upwards [hb] with u hu
  have h0 : 0 ≤ ‖T u0‖ + 1 := by positivity
  have hn := norm_nonneg ((j⁻¹ : Eˣ) : E)
  by_cases hc : u.re ≤ u0.re
  · have e : T u = F u := if_pos hc
    rw [← e]; nlinarith
  · have e : F u = T u * ((j⁻¹ : Eˣ) : E) := by
      rw [show T u = F u * (j : E) from if_neg hc, Units.mul_inv_cancel_right]
    rw [e]
    calc _ ≤ ‖T u‖ * ‖((j⁻¹ : Eˣ) : E)‖ := norm_mul_le _ _
      _ ≤ (‖T u0‖ + 1) * ‖((j⁻¹ : Eˣ) : E)‖ := mul_le_mul_of_nonneg_right hu.le hn
      _ ≤ _ := by nlinarith

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing
