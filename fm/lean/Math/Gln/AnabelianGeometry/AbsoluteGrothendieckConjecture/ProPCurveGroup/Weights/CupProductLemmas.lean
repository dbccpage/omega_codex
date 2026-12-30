import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem wt_cup_lc {A : Type} (f : F → A) (W : Set F) (hW : IsOpen W) (h1 : (1 : F) ∈ W)
    (h : ∀ v w : F, w ∈ W → f (v * w) = f v) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have ho : IsOpen ((fun y => v⁻¹ * y) ⁻¹' W) := hW.preimage (continuous_const.mul continuous_id)
  have hv : v ∈ (fun y => v⁻¹ * y) ⁻¹' W := by simp [h1]
  filter_upwards [ho.mem_nhds hv] with y hy
  have := h v (v⁻¹ * y) hy
  simpa using this

variable {p : ℕ}

theorem wt_cup_k1 (κ : F → ZMod p) (h : ∀ u v : F, κ (u * v) = κ u + κ v) : κ 1 = 0 := by
  have := h 1 1
  rw [one_mul] at this
  linear_combination -this

theorem additive_zmod_map_inv (κ : F → ZMod p) (h : ∀ u v : F, κ (u * v) = κ u + κ v) (v : F) : κ v⁻¹ = -κ v := by
  have := h v v⁻¹
  rw [mul_inv_cancel, wt_cup_k1 κ h] at this
  linear_combination -this

theorem additive_zmod_map_pow (κ : F → ZMod p) (h : ∀ u v : F, κ (u * v) = κ u + κ v) (v : F) (m : ℕ) :
    κ (v ^ m) = m * κ v := by
  induction m with
  | zero => simp [wt_cup_k1 κ h]
  | succ m ih => rw [pow_succ, h, ih]; push_cast; ring

theorem wt_cup_top {A : Type} (κ : F → A) (h : IsLocallyConstant (fun u : (⊤ : Subgroup F) => κ u)) :
    IsLocallyConstant κ := by
  have := h.comp_continuous (f := fun v : F => (⟨v, Subgroup.mem_top v⟩ : (⊤ : Subgroup F)))
    (continuous_id.subtype_mk _)
  exact this

theorem wt_cup_top' {A : Type} (κ : F → A) (h : IsLocallyConstant κ) :
    IsLocallyConstant (fun u : (⊤ : Subgroup F) => κ u) :=
  h.comp_continuous continuous_subtype_val

theorem wt_cup_open (U : Subgroup F) (hU : IsOpen (U : Set F)) (l : F → ZMod p)
    (hl : IsLocallyConstant (fun u : U => l u)) : IsOpen {w : F | w ∈ U ∧ l w = 0} := by
  have h1 : IsOpen {u : U | l u = 0} := hl.isOpen_fiber 0
  have h2 := hU.isOpenMap_subtype_val _ h1
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨⟨w, hw⟩, h, rfl⟩
  · rintro ⟨⟨w', hw'⟩, h, rfl⟩
    exact ⟨hw', h⟩

end

end
end AbsoluteGrothendieck.CurveSurfaceGroup
