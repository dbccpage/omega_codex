import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Statement
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StripContinuity
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def Sub (W : TowerWithFamilies B) (i : W.Fam) : Set ℂ := {s | 3 * W.ι i / 4 ≤ s.re ∧ s.re ≤ 3 * W.ι i / 2}

lemma convex_sub : Convex ℝ (Sub W i) :=
  (convex_halfSpace_re_ge (3 * W.ι i / 4)).inter (convex_halfSpace_re_le (3 * W.ι i / 2))

lemma lip_head {Φ : List (Ptc B) → ℂ} {b : ℝ} (hι : 0 < W.ι i) (hΦ : ArtinGalois.ContourShiftClaims.IsSymmetricBoundedOnStrip W c i Φ b)
    (l : List (Ptc B)) (π : B.Form) (hl : Strip W c i l) (hπ : W.Pool c i π)
    (hr : B.rank π + rkL l ≤ c.R) {z u : ℂ} (hz : z ∈ Sub W i) (hu : u ∈ Sub W i) :
    ‖Φ ((π, z) :: l) - Φ ((π, u) :: l)‖ ≤ b / (W.ι i / 8) * ‖z - u‖ := by
  obtain ⟨-, hb, hd⟩ := hΦ
  have hd := hd l π hl hπ hr
  set U : Set ℂ := {s | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hball : ∀ x ∈ Sub W i, Metric.closedBall x (W.ι i / 8) ⊆ U := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 := (Complex.abs_re_le_norm (y - x)).trans hy
    rw [Complex.sub_re, abs_le] at h1
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s => Φ ((π, s) :: l)) (fun x hx => ?_) (fun x hx => ?_) convex_sub hu hz
  · exact hd.differentiableAt (hUo.mem_nhds (hball x hx (Metric.mem_closedBall_self (by linarith))))
  · refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · exact (hd.mono (hball x hx)).diffContOnCl_ball subset_rfl
    · intro y hy
      have hyU : y ∈ U := hball x hx (Metric.sphere_subset_closedBall hy)
      refine hb _ ?_ ?_
      · intro ξ hξ
        rcases List.mem_cons.1 hξ with rfl | h
        · exact ⟨hπ, hyU.1, hyU.2⟩
        · exact hl ξ h
      · simpa [rkL] using hr

lemma strip_ofFn (hι : 0 < W.ι i) {k : ℕ} {π : Fin k → B.Form} (hπ : ∀ a, W.Pool c i (π a))
    {w : Fin k → ℂ} (hw : ∀ a, w a ∈ Sub W i) : Strip W c i (List.ofFn fun a => (π a, w a)) := by
  intro ξ hξ
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hξ
  obtain ⟨h1, h2⟩ := hw a
  exact ⟨hπ a, by show _ < (w a).re; linarith, by show (w a).re < _; linarith⟩

lemma norm_sub_le_sum_coordinates {Φ : List (Ptc B) → ℂ} {b : ℝ} (hι : 0 < W.ι i) (hΦ : ArtinGalois.ContourShiftClaims.IsSymmetricBoundedOnStrip W c i Φ b) :
    ∀ (k : ℕ) (π : Fin k → B.Form) (l : List (Ptc B)), (∀ a, W.Pool c i (π a)) → Strip W c i l →
      ∑ a, B.rank (π a) + rkL l ≤ c.R → ∀ w v : Fin k → ℂ, (∀ a, w a ∈ Sub W i) → (∀ a, v a ∈ Sub W i) →
      ‖Φ ((List.ofFn fun a => (π a, w a)) ++ l) - Φ ((List.ofFn fun a => (π a, v a)) ++ l)‖ ≤
        b / (W.ι i / 8) * ∑ a, ‖w a - v a‖ := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro π l hπ hl hr w v hw hv
    simp only [List.ofFn_succ, List.cons_append, Fin.sum_univ_succ] at hr ⊢
    set xs := List.ofFn fun a : Fin k => (π a.succ, w a.succ) with hxs
    set ys := List.ofFn fun a : Fin k => (π a.succ, v a.succ) with hys
    have hrk : rkL xs = ∑ a : Fin k, B.rank (π a.succ) := by
      simp [rkL, hxs, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    have hsx : Strip W c i (xs ++ l) := by
      intro ξ hξ
      rcases List.mem_append.1 hξ with h | h
      · exact strip_ofFn hι (fun a => hπ a.succ) (fun a => hw a.succ) ξ h
      · exact hl ξ h
    have h1 := lip_head hι hΦ (xs ++ l) (π 0) hsx (hπ 0)
      (by simp only [rkL, List.map_append, List.sum_append] at *; omega) (hw 0) (hv 0)
    have hsl : Strip W c i ((π 0, v 0) :: l) := by
      intro ξ hξ
      rcases List.mem_cons.1 hξ with rfl | h
      · obtain ⟨ha, hb⟩ := hv 0
        exact ⟨hπ 0, by show _ < (v 0).re; linarith, by show (v 0).re < _; linarith⟩
      · exact hl ξ h
    have h2 := ih (fun a => π a.succ) ((π 0, v 0) :: l) (fun a => hπ a.succ) hsl
      (by simp only [rkL, List.map_cons, List.sum_cons] at *; omega)
      (fun a => w a.succ) (fun a => v a.succ) (fun a => hw a.succ) (fun a => hv a.succ)
    rw [← hxs, ← hys, hΦ.1 _ _ (List.perm_middle (a := (π 0, v 0)) (l₁ := xs) (l₂ := l)),
      hΦ.1 _ _ (List.perm_middle (a := (π 0, v 0)) (l₁ := ys) (l₂ := l))] at h2
    calc ‖Φ ((π 0, w 0) :: (xs ++ l)) - Φ ((π 0, v 0) :: (ys ++ l))‖
        ≤ ‖Φ ((π 0, w 0) :: (xs ++ l)) - Φ ((π 0, v 0) :: (xs ++ l))‖ +
          ‖Φ ((π 0, v 0) :: (xs ++ l)) - Φ ((π 0, v 0) :: (ys ++ l))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

end ArtinGaloisProofs.StripContinuity

namespace ArtinGalois.ContourShiftClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGaloisProofs.StripContinuity

theorem kCont_holds : SymmetricJointContinuity := by
  intro B c W i Φ b hι hΦ k π hπ hr
  refine (LipschitzOnWith.of_dist_le' (K := |b / (W.ι i / 8)| * k) fun w hw v hv => ?_).continuousOn
  have h := norm_sub_le_sum_coordinates hι hΦ k π [] hπ (fun ξ hξ => absurd hξ (by simp)) (by simpa [rkL] using hr) w v hw hv
  simp only [List.append_nil] at h
  rw [dist_eq_norm, dist_eq_norm]
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self _) ?_ (Finset.sum_nonneg fun a _ => norm_nonneg _) (abs_nonneg _)
  calc ∑ a, ‖w a - v a‖ ≤ ∑ _a : Fin k, ‖w - v‖ := Finset.sum_le_sum fun a _ => norm_le_pi_norm (w - v) a
    _ = k * ‖w - v‖ := by simp

end ArtinGalois.ContourShiftClaims
