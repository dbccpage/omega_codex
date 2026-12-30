import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Discs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Metric Set

namespace Harnack
variable {Z : Finset ℂ} {r M t : ℝ} {z : ℂ}

def radialMove (Z : Finset ℂ) (r M : ℝ) (z : ℂ) : ℂ :=
  (M / max M ‖z‖ - 1) • z + ∑ a ∈ Z, (r / min r ‖z - a‖ - 1) • (z - a)

theorem continuous_radialMove (hr : 0 < r) (hM : 0 < M) :
    Continuous fun z : {z : ℂ // z ∉ Z} => radialMove Z r M z := by
  refine Continuous.add ?_ (continuous_finsetSum _ fun a ha => ?_)
  · have (z : {z : ℂ // z ∉ Z}) : max M ‖z.val‖ ≠ 0 := by positivity
    fun_prop (disch := exact this)
  · have (z : {z : ℂ // z ∉ Z}) : min r ‖z.val - a‖ ≠ 0 :=
      (lt_min hr (norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_of_not_mem ha z.2).symm))).ne'
    fun_prop (disch := exact this)

theorem radialMove_of_far (hr : 0 < r) (h : ∀ a ∈ Z, r ≤ ‖z - a‖) :
    radialMove Z r M z = (M / max M ‖z‖ - 1) • z := by
  rw [radialMove, Finset.sum_eq_zero fun a ha => by simp [h a ha, hr.ne'], add_zero]

theorem radialMove_eq_zero (hr : 0 < r) (hM : 0 < M) (hz : ‖z‖ ≤ M) (h : ∀ a ∈ Z, r ≤ ‖z - a‖) :
    radialMove Z r M z = 0 := by
  simp [radialMove_of_far hr h, hz, hM.ne']

theorem norm_add_radial (hz : z ≠ 0) (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖z + t • (r / ‖z‖ - 1) • z‖ = (1 - t) * ‖z‖ + t * r := by
  have h₀ := ht.1
  have h₁ := sub_nonneg.2 ht.2
  have hn := norm_pos_iff.2 hz
  rw [show z + t • (r / ‖z‖ - 1) • z = (1 - t + t * (r / ‖z‖)) • z by module, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  field_simp

theorem radialMove_spec (hr : 0 < r) (hM : 0 < M) (hZ : ∀ a ∈ Z, ‖a‖ + r ≤ M)
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 2 * r ≤ ‖a - b‖) (hz : z ∉ Z) (ht : t ∈ Icc (0 : ℝ) 1)
    {w : ℂ} (hw : w = z + t • radialMove Z r M z) :
    w ∉ Z ∧ (t = 1 → ‖w‖ ≤ M ∧ ∀ a ∈ Z, r ≤ ‖w - a‖) := by
  by_cases! hfar : ∀ a ∈ Z, r ≤ ‖z - a‖
  · rcases le_total ‖z‖ M with hle | hle
    · rw [radialMove_eq_zero hr hM hle hfar, smul_zero, add_zero] at hw
      subst hw
      exact ⟨hz, fun _ => ⟨hle, hfar⟩⟩
    rw [radialMove_of_far hr hfar, max_eq_right hle] at hw
    have hn := norm_add_radial (norm_pos_iff.1 (hM.trans_le hle)) hM ht
    rw [← hw] at hn
    have : M ≤ ‖w‖ := by nlinarith [ht.2]
    exact ⟨fun h => by linarith [hZ w h], fun h => ⟨by simp [hn, h], fun a ha => by
      linarith [hZ a ha, norm_sub_norm_le w a]⟩⟩
  obtain ⟨a, ha, hlt⟩ := hfar
  have near (v : ℂ) (hv : ‖v - a‖ ≤ r) : ‖v‖ ≤ M ∧ ∀ b ∈ Z, b ≠ a → r ≤ ‖v - b‖ :=
    ⟨by linarith [hZ a ha, norm_sub_norm_le v a], fun b hb hba => by
      linarith [hsep b hb a ha hba, norm_sub_le_norm_sub_add_norm_sub b v a, norm_sub_rev b v]⟩
  have hza : z - a ≠ 0 := sub_ne_zero.2 fun e => hz (e ▸ ha)
  obtain ⟨h₁, h₂⟩ := near z hlt.le
  rw [radialMove, max_eq_left h₁, div_self hM.ne', sub_self, zero_smul, zero_add,
    Finset.sum_eq_single_of_mem a ha fun b hb hba => by simp [h₂ b hb hba, hr.ne'],
    min_eq_right hlt.le] at hw
  have hn := norm_add_radial hza hr ht
  rw [sub_add_eq_add_sub, ← hw] at hn
  obtain ⟨h₃, h₄⟩ := near w (by nlinarith [ht.2])
  have hpos : 0 < ‖w - a‖ := by nlinarith [ht.1, norm_pos_iff.2 hza]
  refine ⟨fun h => ?_, fun h => ⟨h₃, fun b hb => ?_⟩⟩
  · exact hr.not_ge (by simpa using h₄ w h (sub_ne_zero.1 (norm_pos_iff.1 hpos)))
  · rcases eq_or_ne b a with rfl | hba
    exacts [by simp [hn, h], h₄ b hb hba]

end Harnack

open Harnack in
theorem thickPartConnected : ThickPartConnected := by
  intro D Γ X _ _ _ W
  have := W.connectedSpace
  have hM : (0 : ℝ) < 2 ^ (D + 2) := by positivity
  have hr := inv_pos.2 hM
  have h₁ : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ one_le_two
  have spec (t : unitInterval) (x : X) := radialMove_spec hr hM
    (fun a ha => by
      rw [pow_add, mul_inv]
      linarith [W.norm_le a ha, inv_le_one_of_one_le₀ h₁])
    (fun a ha b hb hab => by
      rw [pow_add, mul_inv]
      linarith [W.le_norm_sub a ha b hb hab, norm_nonneg (a - b)]) (W.proj x).2 t.2 rfl
  let H : C(unitInterval × X, {z : ℂ // z ∉ W.punctures}) :=
    ⟨fun q => ⟨_, (spec q.1 q.2).1⟩, (W.continuous_proj_val.snd'.add
      (continuous_subtype_val.fst'.smul
        ((continuous_radialMove hr hM).comp W.isCoveringMap.continuous).snd')).subtype_mk _⟩
  have h₀ (x : X) : H (0, x) = W.proj (ContinuousMap.id X x) := by simp [H]
  obtain ⟨F, hF, hF₀⟩ : ∃ F : C(unitInterval × X, X),
      (∀ q, W.proj (F q) = H q) ∧ ∀ x, F (0, x) = x :=
    ⟨_, congrFun (W.isCoveringMap.liftHomotopy_lifts H _ h₀),
      W.isCoveringMap.liftHomotopy_zero H _ h₀⟩
  convert isConnected_range (f := fun x => F (1, x)) (by fun_prop)
  refine Subset.antisymm (fun x hx => ⟨x, ?_⟩) (range_subset_iff.2 fun x => ?_)
  · refine (W.isCoveringMap.const_of_comp (g := fun t => F (t, x)) (by fun_prop)
      (fun t t' => ?_) 1 0).trans (hF₀ x)
    simp [hF, H, radialMove_eq_zero hr hM hx.1 hx.2]
  · rw [Covering.thick, mem_ofPred_eq, hF]
    exact (spec 1 x).2 rfl

end MainClauses.AnabelianReciprocity.ProP.Index
