import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability.Lift
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Configuration

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n : ℕ} {α : Aut (ProSurface g n)} {β : Aut (ProSurface g (n + 1))}

theorem Stability.isStep_inn (k : ProSurface g (n + 1)) : IsStep (inn (hat fillLast k)) (inn k) :=
  ⟨by simp, ⟨1, mapsCusp_innerAut k⟩, mapsCusp_innerAut k _, fun _ =>
    (mul_mem_cancel_right (inv_mem (innerAut_mem_braids _ k))).trans (mul_mem_cancel_left (innerAut_mem_braids _ k))⟩

open Stability in
theorem IsStep.exists_next (hyp : 2 < 2 * g + n) (h : IsStep α β) (hc : KeepsCusps β) : ∃ γ, IsStep β γ := by
  obtain ⟨k, hk⟩ := h.last
  have : Normalises ((inn k)⁻¹ * β) := ⟨fun i => (mapsCusp_innerAut k i).inv.mul (hc i), fun z => by
    rw [← SetLike.mem_coe, ← (EquivLike.injective (inn k)).mem_set_image, ← hk, Aut.mul_apply,
      Aut.apply_inv_self, (EquivLike.injective β).mem_set_image, SetLike.mem_coe],
    ((isStep_inn k).inv.mul h).normalises⟩
  obtain ⟨γ, hγ⟩ := this.exists_isStep hyp
  exact ⟨inn (hat splitLast k) * γ, by simpa using (isStep_inn (hat splitLast k)).mul hγ⟩

theorem IsLift.mem_admissible (hyp : 2 < 2 * g + n) (h : IsLift (n.le_add_right 1) α β) :
    outer α ∈ admissible g n := by
  have step : IsStep α β := ⟨h.fill_apply, ⟨1, h.keepsCusps⟩, h.keepsCusps _, (extension_iff hyp _ β).1 h.extension⟩
  obtain ⟨B, hB, e, -⟩ := HyperbolicCurveLGroup.exists_tower (α := α) (fun _ α => ∃ β, IsStep α β ∧ KeepsCusps β) ⟨β, step, h.keepsCusps⟩
    fun N hN _ ⟨β, h, hc⟩ =>
      ⟨β, (h.exists_next (by omega) hc).imp fun _ h' => ⟨h', (h'.keepsCusps_iff (by omega)).2 hc⟩, h⟩
  exact (admissible_iff hyp α).2 ⟨(step.keepsCusps_iff hyp).1 h.keepsCusps, B, hB, e⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
