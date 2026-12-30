import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.LagrangeInterpolation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Taylor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VanishingHessians
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.BaseFunctions

namespace FormsAsCovers.Infinity.True.Single

open Finset Complex Near.Arch FormsAsCovers.Infinity.Norm
open Newton (tw)
open Thom (dyCovector)
open scoped ContDiff ComplexConjugate

noncomputable section

variable {n : ℕ} {x : Point n} {ι : Type} [Fintype ι] {δ B C : ℝ} {node : ι → ℝ} {κ : ι → ℝ → ℝ} {S : Set (Idx n → ℂ)}

theorem jet_comp {φ : ℝ → ℝ} {f : Point n → ℝ} (s : ContDiff ℝ ∞ φ) (t : ContDiff ℝ ∞ f) {v d} (j : Patch.Jet x (f ·) v d 0) :
    Patch.Jet x (φ <| f ·) (φ (f x)) (fun e a => iteratedDeriv 1 φ (f x) * d e a) fun a b => iteratedDeriv 2 φ (f x) * (d false a * d true b - d false b * d true a) := by
  have real {f : Point n → ℝ} (t : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (f · : _ → ℂ) := ofRealCLM.contDiff.comp t
  have chain {φ : ℝ → ℝ} (s : ContDiff ℝ ∞ φ) e a : der e a (fun x => (φ (f x) : ℂ)) = fun x => deriv φ (f x) * der e a (f · : _ → ℂ) x := funext fun x => by
    have a : fderiv ℝ (fun x => (φ (f x) : ℂ)) x = _ := (ofRealCLM.hasFDerivAt.comp x ((diff s).hasDerivAt.comp_hasFDerivAt x (diff t).hasFDerivAt)).fderiv
    have b : fderiv ℝ (f · : _ → ℂ) x = _ := (ofRealCLM.hasFDerivAt.comp x (diff t).hasFDerivAt).fderiv
    simp [der, Newton.wirtingerDeriv, a, b]; ring
  obtain ⟨-, first, second⟩ := j.unique (k := (f ·)) ⟨_, real t, .rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ .rfl
  have s' : ContDiff ℝ ∞ (deriv φ) := s.iterate_deriv 1
  refine ⟨_, real (f := (φ <| f ·)) (s.comp t), .rfl, rfl, by simp [chain s, first], fun a b => ?_⟩
  have := second a b
  simp only [curl, chain s, der_mul (real (f := (deriv φ <| f ·)) (s'.comp t)) (contDiff_der (real t) _ _), chain s', first, iteratedDeriv_succ, iteratedDeriv_zero,
    Pi.zero_apply] at this ⊢
  linear_combination -((deriv φ (f x) : ℝ) : ℂ) * this

theorem by₂_smul_cross (c : ℂ) (a b : Idx n → ℂ) (v) : by₂ (fun i j => c * (a i * b j - a j * b i)) v = by₁ a (by₁ b (c • v)) := by
  have swap := by₁_twice (a + b) v
  have expand (a b : Idx n → ℂ) : by₁ a (by₁ b v) = ∑ i, ∑ j, (a i * b j) • wedge i (wedge j v) := by
    have e (a : Idx n → ℂ) v : by₁ a v = ∑ i, a i • wedge i v := by simp [by₁, Fintype.linearCombination_apply]
    rw [e, e]; simp only [map_sum, map_smul, smul_sum, mul_smul]
  have : by₂ (fun i j => c * (a i * b j - a j * b i)) v = (2⁻¹ * c) • (by₁ a (by₁ b v) - by₁ b (by₁ a v)) := by
    simp only [expand, by₂, ← sum_sub_distrib, smul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module
  simp only [map_add, LinearMap.add_apply, by₁_twice, this, map_smul] at swap ⊢
  linear_combination (norm := module) -((2⁻¹ : ℂ) * c) • swap

def slopes (x : Point n) (v : ExteriorFockSpace (Idx n)) (a : Bool → ExteriorFockSpace (Idx n)) (c : ExteriorFockSpace (Idx n)) : Jet n := letI w := detAt x ^ 4
  (v, by₁ (dyCovector true x) ((4 * conj w) • a true), by₁ (dyCovector false x) ((-4 * w) • a false), by₁ (dyCovector true x) (by₁ (dyCovector false x) ((-16 * (w * conj w)) • c)))

def IsStencil.bump (h : IsStencil δ B node κ) (i : ι × ι) : Fn n := ⟨fun x => gridWeight κ 0 0 i (detAt x ^ 4),
  ((h.smooth _).comp (reCLM.contDiff.comp (Newton.contDiff_detAt.pow 4))).mul ((h.smooth _).comp (imCLM.contDiff.comp (Newton.contDiff_detAt.pow 4))), fun _ _ _ _ => rfl⟩

theorem IsStencil.times_bump (h : IsStencil δ B node κ) (ne : detAt x ≠ 0) (i v) : letI D k l := (gridWeight κ k l i (detAt x ^ 4) : ℂ) • v
    times x (h.bump i) v = slopes x (D 0 0) (fun e => (2⁻¹ : ℂ) • (D 1 0 - tw e I • D 0 1)) ((4⁻¹ : ℂ) • (D 2 0 + D 0 2)) := by
  have a := Patch.jet_of_zero (x := x) Newton.contDiff_detAt false (by simp [der_false_det])
  have b := Patch.jet_of_zero (x := x) (h := fun x => conj (detAt x)) (conjCLE.contDiff.comp Newton.contDiff_detAt) true (by simp [der_true_conj])
  have part {f : Point n → ℂ} (c d : ℂ) (e : ∀ x, c * detAt x ^ 4 + d * conj (detAt x ^ 4) = f x) :
      Patch.Jet x f (f x) (fun e j => cond e (-4 * c * detAt x ^ 4 * dyCovector false x j) (4 * d * conj (detAt x) ^ 4 * dyCovector true x j)) 0 :=
    (((Patch.Jet.const c).mul ((a.mul a).mul (a.mul a))).add ((Patch.Jet.const d).mul ((b.mul b).mul (b.mul b)))).congr (fun y => by rw [← e, map_pow]; ring)
      (by rw [← e, map_pow]; ring) (by rintro (_ | _) j <;> simp [der_false_det, der_true_conj, der_true_det ne, der_false_conj ne] <;> ring)
      (by simp [der_false_det, der_true_conj])
  have four := Newton.contDiff_detAt (n := n) |>.pow 4
  obtain ⟨-, first, second⟩ := Patch.Jet.unique (h := cx (h.bump i)) ⟨_, Norm.smooth (h.bump i), .rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    ((jet_comp (f := fun x => (detAt x ^ 4).re) (h.smooth i.1) (reCLM.contDiff.comp four) (part 2⁻¹ 2⁻¹ fun _ => by rw [re_eq_add_conj]; ring)).mul
      (jet_comp (f := fun x => (detAt x ^ 4).im) (h.smooth i.2) (imCLM.contDiff.comp four) (part (-I / 2) (I / 2) fun _ => by rw [im_eq_sub_conj, ← div_div, div_I]; ring)))
    (.of_forall fun _ => ofReal_mul ..)
  have one e : derivLinearMap x e (h.bump i) = (cond e (-4) 4 * tw (!e) (detAt x ^ 4) * (2⁻¹ * (gridWeight κ 1 0 i (detAt x ^ 4) - tw (!e) I * gridWeight κ 0 1 i (detAt x ^ 4)))) • dyCovector (!e) x :=
    funext fun j => (first e j).trans (by cases e <;> simp [gridWeight] <;> ring)
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  iterate 2 simp only [times, slopes, one, map_smul, map_sub, LinearMap.smul_apply, Bool.not_false, Bool.not_true, Newton.tw_true, Newton.tw_false, cond]; module
  simp only [times, slopes, ← add_smul, smul_smul]
  rw [← by₂_smul_cross]; congr 1; ext j k
  refine (second j k).trans ?_
  simp only [gridWeight, cond, iteratedDeriv_zero, ofReal_mul, map_pow]; ring_nf; simp only [I_sq]; ring

theorem norm_log_le {u : ℂ} (small : ‖u‖ ≤ 2⁻¹) : ‖log (1 + u) / 4‖ ≤ ‖u‖ := by
  grw [norm_div, norm_log_one_add_half_le_self (by simpa)]; simp; linarith [norm_nonneg u]

theorem HasTaylor.fourth {θ Δ} (h : HasTaylor S x θ Δ C) (ne : detAt x ≠ 0) : ∃ (a : _) (b : Bool → Bool → _), θ = slopes x θ.1 a (b true false + b false true) ∧
    ∀ v : ℂ, letI u := v / detAt x ^ 4; ‖u‖ ≤ 2⁻¹ →
      Size S (2 * (n - 1)) (Δ (log (1 + u) / 4) - (∑ e, tw e v • a e + ∑ e, ∑ f, (tw e v * tw f v) • b e f)) (20 * C * ‖u‖ ^ 3) := by
  obtain ⟨a, b, eq, p, q, rest⟩ := h
  replace ne := pow_ne_zero 4 ne
  simp only [slopes]
  generalize detAt x ^ 4 = w at ne
  have ne' : conj w ≠ 0 := by simpa
  refine ⟨fun e => (4 * tw e w)⁻¹ • a e, fun e f => (32 * tw e w * tw f w)⁻¹ • (b e f - (if e = f then 4 else 0 : ℂ) • a e), Prod.ext rfl ?_, fun v small => ?_⟩
  · simp only [eq, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, ite_false, zero_smul, sub_zero, map_smul, map_add, Newton.tw_true, Newton.tw_false]
    refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> norm_num
  have pC := (p true).nonneg; have short := norm_log_le small
  have third : ‖log (1 + v / w) / 4 - (v / w / 4 - (v / w) ^ 2 / 8)‖ ≤ ‖v / w‖ ^ 3 := by
    generalize v / w = u at small
    rw [show log (1 + u) / 4 - (u / 4 - u ^ 2 / 8) = (log (1 + u) - logTaylor (2 + 1) u) / 4 by simp [logTaylor, sum_range_succ]; ring]
    grw [norm_div, norm_log_sub_logTaylor_le 2 (by linarith), ← show 2⁻¹ ≤ 1 - ‖u‖ by linarith]; norm_num; linarith [pow_nonneg (norm_nonneg u) 3]
  generalize log (1 + v / w) / 4 = h at short third
  have second : ‖h - v / w / 4‖ ≤ ‖v / w‖ ^ 2 := by
    generalize v / w = u at small third
    grw [show h - u / 4 = h - (u / 4 - u ^ 2 / 8) - u ^ 2 / 8 by ring, norm_sub_le, third]; simp; nlinarith [sq_nonneg ‖u‖]
  have product e f : ‖2⁻¹ * (tw e h * tw f (h - v / w / 4) + tw e (h - v / w / 4) * tw f (v / w / 4))‖ ≤ ‖v / w‖ ^ 3 := by
    generalize v / w = u at short second
    grw [norm_mul, norm_add_le]; simp only [norm_mul, Newton.norm_tw]; grw [short, second]; simp; linarith [pow_nonneg (norm_nonneg u) 3]
  convert (((rest h (by linarith)).plus (Size.sum fun e => Newton.norm_tw e _ ▸ (p e).smul (tw e (h - (v / w / 4 - (v / w) ^ 2 / 8))))).plus
    (Size.sum fun e => Size.sum fun f => ((q e f).smul _).of_le (mul_le_mul_of_nonneg_right (product e f) pC))).of_le (d := 20 * C * ‖v / w‖ ^ 3)
    (by grw [short, third]; simp only [Fintype.card_bool]; push_cast; linarith [mul_nonneg pC (pow_nonneg (norm_nonneg (v / w)) 3)]) using 1
  simp only [Fintype.sum_bool, Newton.tw_true, Newton.tw_false, map_sub, map_div₀, map_pow, map_ofNat, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
  module

def IsSlight (S : Set (Idx n → ℂ)) (x : Point n) (θ : Jet n) (c : ℝ) : Prop := Size S (2 * (n - 1)) θ.1 c ∧ ∃ a : Fin 3 → ExteriorFockSpace (Idx n),
  θ.2 = (by₁ (dyCovector true x) (a 0), by₁ (dyCovector false x) (a 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (a 2))) ∧ ∀ i, Size S (2 * (n - 1)) (a i) c

set_option maxHeartbeats 400000 in
theorem IsStencil.isSlight (h : IsStencil δ B node κ) (pos : 0 < δ) (small : δ ≤ 1 / 128) {θ Δ} (taylor : HasTaylor S x θ Δ C) (det : ‖detAt x‖ ∈ Set.Icc 2⁻¹ 3)
    {v : ι × ι → _} (near : ∀ i, ‖corner node i - detAt x ^ 4‖ ≤ 4 * δ → Size S (2 * (n - 1)) (v i - (θ.1 + Δ (log (corner node i / detAt x ^ 4) / 4))) (δ ^ 3)) :
    IsSlight S x (∑ i, times x (h.bump i) (v i) - θ) (10 ^ 6 * (B ^ 2 * (1 + 20 * C * 64 ^ 3) * δ)) := by
  have ne : detAt x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by simp) det.1)
  have pC : 0 ≤ C := (taylor.choose_spec.choose_spec.2.1 true).nonneg
  obtain ⟨a, b, eq, rest⟩ := taylor.fourth ne
  obtain ⟨low, up⟩ : 2⁻¹ ^ 4 ≤ ‖detAt x ^ 4‖ ∧ ‖detAt x ^ 4‖ ≤ 81 := by rw [norm_pow]; exact ⟨by grw [det.1], by grw [det.2]; norm_num⟩
  simp only [h.times_bump ne, slopes] at eq ⊢
  generalize detAt x ^ 4 = w at *
  have key := h.size (S := S) (d := 2 * (n - 1)) (v := v) (K := 1 + 20 * C * 64 ^ 3) pos (by linarith) up (c := ![![θ.1, ∑ e, tw e I • a e, ∑ e, ∑ f, (tw e I * tw f I) • b e f],
    ![∑ e, a e, ∑ e, ∑ f, (tw e I + tw f I) • b e f, 0], ![∑ e, ∑ f, b e f, 0, 0]]) (by positivity) fun i close => by
      have le : ‖(corner node i - w) / w‖ ≤ 64 * δ := by grw [norm_div, close, ← low]; norm_num; linarith
      have := (rest _ (le.trans (by linarith))).of_le (d := 20 * C * (64 * δ) ^ 3) (by gcongr)
      rw [one_add_div (norm_pos_iff.1 (by linarith)), add_sub_cancel] at this
      convert (near i close).plus this using 1
      swap; · ring
      generalize corner node i - w = u
      have split e : tw e u = u.re + u.im * tw e I := by cases e <;> apply Complex.ext <;> simp
      simp only [Fin.sum_univ_three, Fintype.sum_bool, split, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; module
  generalize B ^ 2 * (1 + 20 * C * 64 ^ 3) * δ = c at key
  let D k l := ∑ i, (gridWeight κ k l i w : ℂ) • v i
  have pc := (key 0 0 (by simp)).nonneg
  have first e : Size S (2 * (n - 1)) ((2⁻¹ : ℂ) • (D 1 0 - tw e I • D 0 1) - a e) c := by
    convert (((key 1 0 (by simp)).sub ((key 0 1 (by simp)).smul (tw e I))).smul 2⁻¹).of_le (d := c) (by simp; linarith) using 1
    cases e <;> simp [D, -Complex.coe_smul] <;> match_scalars <;> ring_nf <;> norm_num
  have second : Size S (2 * (n - 1)) ((4⁻¹ : ℂ) • (D 2 0 + D 0 2) - (b true false + b false true)) c := by
    convert (((key 2 0 (by simp)).plus (key 0 2 (by simp))).smul 4⁻¹).of_le (d := c) (by simp; linarith) using 1
    simp [D, -Complex.coe_smul]; module
  refine ⟨by simpa [Prod.fst_sum] using (key 0 0 (by simp)).of_le (by linarith), ![(4 * conj w) • ((2⁻¹ : ℂ) • (D 1 0 - tw true I • D 0 1) - a true),
    (-4 * w) • ((2⁻¹ : ℂ) • (D 1 0 - tw false I • D 0 1) - a false), (-16 * (w * conj w)) • ((4⁻¹ : ℂ) • (D 2 0 + D 0 2) - (b true false + b false true))], ?_, fun i => ?_⟩
  · rw [eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum, Matrix.cons_val, ← map_sum, ← map_sub, ← smul_sum, ← smul_sub,
      sum_sub_distrib, sum_add_distrib, D]
  fin_cases i
  on_goal 3 => exact (second.smul _).of_le (mul_le_mul_of_nonneg_right (by simp; nlinarith only [up, norm_nonneg w]) pc)
  all_goals exact ((first _).smul _).of_le (by simp; grw [up]; linarith)

end

end FormsAsCovers.Infinity.True.Single
