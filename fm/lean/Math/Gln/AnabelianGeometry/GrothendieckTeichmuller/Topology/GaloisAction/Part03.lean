import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

def CircleAroundPuncture {S : Set ℂ} (b : ℂ) (z : Lf S) (hb : b ∈ S)
    (h : ∀ s ∈ S, s ≠ b → ‖z.1 - b‖ < ‖s - b‖) : C(ℝ, Lf S) where
  toFun r := ⟨b + ex r * (z.1 - b), by
    intro hm
    by_cases he : b + ex r * (z.1 - b) = b
    · have h0 : ex r * (z.1 - b) = 0 := by linear_combination he
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact circleExp_ne_zero r h1
      · exact z.2 ((sub_eq_zero.1 h1) ▸ hb)
    · have h2 := h _ hm he
      rw [add_sub_cancel_left, norm_mul, norm_circleExp₂, one_mul] at h2
      exact lt_irrefl _ h2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold ex; fun_prop

theorem circleAroundPuncture_val {S : Set ℂ} (b : ℂ) (z : Lf S) (hb : b ∈ S)
    (h : ∀ s ∈ S, s ≠ b → ‖z.1 - b‖ < ‖s - b‖) (r : ℝ) :
    (CircleAroundPuncture b z hb h r).1 = b + ex r * (z.1 - b) := rfl

theorem circleAroundPuncture_per {S : Set ℂ} (b : ℂ) (z : Lf S) (hb : b ∈ S)
    (h : ∀ s ∈ S, s ≠ b → ‖z.1 - b‖ < ‖s - b‖) (r : ℝ) :
    CircleAroundPuncture b z hb h (r + 1) = CircleAroundPuncture b z hb h r := by
  apply Subtype.ext
  rw [circleAroundPuncture_val, circleAroundPuncture_val, circleExp_add, circleExp_one₂, mul_one]

section
variable {X : Type} [TopologicalSpace X]

def CurveSegmentClass (c : C(ℝ, X)) (a b : ℝ) : G X := cls ((RealSegmentPath a b).map c.continuous)

theorem curveSegmentClass_trans (c : C(ℝ, X)) (a b d : ℝ) :
    CurveSegmentClass c a d = CurveSegmentClass c b d * CurveSegmentClass c a b :=
  pathClass_eq_mul_of_simplyConnected c (RealSegmentPath a b) (RealSegmentPath b d) (RealSegmentPath a d) rfl rfl rfl _ _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem apply_add_natCast_of_periodic (c : C(ℝ, X)) (hper : ∀ r, c (r + 1) = c r) (r : ℝ) (n : ℕ) :
    c (r + n) = c r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, hper, ih]

theorem curveSegmentClass_one (c : C(ℝ, X)) (hper : ∀ r, c (r + 1) = c r) {x : X} (γ : Path x x)
    (hγ : ∀ u : unitInterval, γ u = c u) (n : ℕ) :
    CurveSegmentClass c (n : ℝ) ((n : ℝ) + 1) = cls γ := by
  unfold CurveSegmentClass
  refine cls_congr _ _ fun s => ?_
  rw [hγ]
  show c ((n : ℝ) + (s : ℝ) * ((n : ℝ) + 1 - n)) = c s
  rw [show (n : ℝ) + (s : ℝ) * ((n : ℝ) + 1 - n) = (s : ℝ) + n by ring, apply_add_natCast_of_periodic c hper]

theorem curveSegmentClass_pow (c : C(ℝ, X)) (hper : ∀ r, c (r + 1) = c r) {x : X} (γ : Path x x)
    (hγ : ∀ u : unitInterval, γ u = c u) (n : ℕ) :
    CurveSegmentClass c 0 (n : ℝ) = cls γ ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, pow_zero]
    exact mul_eq_left.1 (curveSegmentClass_trans c 0 0 0).symm
  | succ n ih =>
    rw [Nat.cast_succ, curveSegmentClass_trans c 0 n, ih, curveSegmentClass_one c hper γ hγ n, pow_succ']
end
