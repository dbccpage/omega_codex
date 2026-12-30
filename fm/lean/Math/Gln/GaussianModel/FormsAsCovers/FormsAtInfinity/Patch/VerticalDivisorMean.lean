import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.CurveLaplacian
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology Fn Real

theorem exists_below {E : Type} [AddCommGroup E] [Module ℝ E] (Le : E → ℝ → Prop) (zero : Le 0 0)
    (add : ∀ {f g a b}, Le f a → Le g b → Le (f + g) (a + b)) (smul : ∀ {f a} {t : ℝ}, 0 < t → Le f a → Le (t • f) (t * a))
    (pos : ∀ {a}, Le 0 a → 0 ≤ a) : ∃ μ : E →ₗ[ℝ] ℝ, ∀ {f a b}, Le f a → Le (-f) b → μ f ≤ a := by
  let B : Submodule ℝ E := ⟨⟨⟨{f | ∃ a b, Le f a ∧ Le (-f) b},
    fun ⟨_, _, a, b⟩ ⟨_, _, c, d⟩ => ⟨_, _, add a c, by rw [neg_add]; exact add b d⟩⟩, 0, 0, zero, by simpa⟩, by
      rintro t f ⟨_, _, a, b⟩
      obtain l | rfl | l := lt_trichotomy t 0
      · exact ⟨_, _, by rw [← neg_smul_neg]; exact smul (neg_pos.2 l) b, by rw [← neg_smul]; exact smul (neg_pos.2 l) a⟩
      · exact ⟨0, 0, by simpa, by simpa⟩
      · exact ⟨_, _, smul l a, by rw [← smul_neg]; exact smul l b⟩⟩
  let N (f : B) := sInf {a | Le f a}
  have le {f : B} {a} (h : Le f a) : N f ≤ a :=
    have ⟨_, b, _, k⟩ := f.2
    csInf_le ⟨-b, fun a h => neg_le_iff_add_nonneg.2 (pos (by simpa using add h k))⟩ h
  have ge {f : B} {c} (h : ∀ a, Le f a → c ≤ a) : c ≤ N f := have ⟨a, _, k, _⟩ := f.2; le_csInf ⟨a, k⟩ h
  obtain ⟨g, -, H⟩ := exists_extension_of_le_sublinear ⟨⊥, 0⟩ N
    (fun t p f => le_antisymm ((inv_mul_le_iff₀ p).1 (ge fun a h => (inv_mul_le_iff₀ p).2 (le (smul p h))))
      (ge fun a h => (le_inv_mul_iff₀ p).1 (le (by simpa [p.ne'] using smul (inv_pos.2 p) h))))
    (fun f g => sub_le_iff_le_add.1 (ge fun a h => sub_le_comm.1 (ge fun b k => sub_le_iff_le_add'.2 (le (add h k)))))
    fun x => ge fun a h => pos (by rwa [show x.1 = 0 from x.2] at h)
  obtain ⟨μ, rfl⟩ := g.exists_extend
  exact ⟨μ, fun h k => (H ⟨_, _, _, h, k⟩).trans (le h)⟩

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] {A : units P} {D E : P → ℝ}

theorem exists_wall_le (v : IsVertical (fib A) D) (hE : IsDivisor E) (Ω : Graph.Cycle P) : ∃ K, ∀ {u s : Fn A} {η δ : ℝ},
    0 ≤ η → 0 < δ → (∀ p, 0 ≤ u p ∧ fib A p * u p ≤ η * D p) →
    (∀ p, u p ≠ 0 → 0 < s p ∧ s p ≤ δ ∧ E p = -(fib A p * log (s p))) → |meet Ω u s| ≤ K * (η * δ) := by
  induction Ω using cycle_induction with
  | add x y a b =>
    obtain ⟨K, a⟩ := a
    obtain ⟨L, b⟩ := b
    refine ⟨K + L, fun h₁ h₂ h₃ h₄ => ?_⟩
    grw [add_mul, ← a h₁ h₂ h₃ h₄, ← b h₁ h₂ h₃ h₄, ← abs_add_le]; simp [meet_apply, mul_add]
  | smul c x a =>
    obtain ⟨K, a⟩ := a
    refine ⟨|c| * K, fun h₁ h₂ h₃ h₄ => ?_⟩
    grw [mul_assoc, ← a h₁ h₂ h₃ h₄]; simp [meet_apply]
  | nef x n =>
  obtain ⟨M, -, hM⟩ := (hE.abs.add (convex_fib A).isDivisor).exists_le
  obtain ⟨H, dom⟩ := hE
  obtain ⟨B, bound⟩ := exists_bound (cl D * x)
  refine ⟨|M * B| + deg (cl D * cl H * x), fun {u s η δ} pη pδ le sub => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, δ = exp (-l) := ⟨-log δ, by rw [neg_neg, exp_log pδ]⟩
  have z := fib_nonneg A
  let X (p) := l * fib A p - E p
  let W (p) := max (X p) 0 + fib A p * exp (min (X p / fib A p) 0)
  have tangent {t : ℝ} (h : t ≤ 0) (q) : exp t * X q + exp t * (1 - t) * fib A q ≤ W q := by
    have e (y) : exp t * (y - t + 1) ≤ exp y := by grw [add_one_le_exp, ← exp_add, add_sub_cancel]
    have o := exp_le_one_iff.2 h
    simp only [W]
    obtain m | m := le_total 0 (X q)
    · rw [max_eq_left m, min_eq_right (div_nonneg m (z q))]; nlinarith [e 0, z q]
    rw [max_eq_right m, min_eq_left (div_nonpos_of_nonpos_of_nonneg m (z q))]
    obtain k | k := (z q).eq_or_lt
    · rw [← k]; nlinarith [exp_pos t]
    · grw [← e]; exact le_of_eq (by field_simp; ring)
  have dW := IsOperation.convex (M := 1) (u := ![X, fib A]) (w := W) (H := ![fun p => |l| * fib A p + H p, fib A]) (fun p => ?_)
    (Fin.forall_fin_two.2 ⟨((convex_fib A).dominates.mul le_rfl).sub dom, (convex_fib A).dominates⟩)
  swap
  · by_cases k : X p < 0 ∧ fib A p = 0
    · exact ⟨0, by simp, by simp [W, k.1.le, k.2], fun q => by have := z q; simp [W]; positivity⟩
    have h := min_le_right (X p / fib A p) 0
    refine ⟨![exp _, exp _ * (1 - _)], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, fun q => (Fin.sum_univ_two _).trans_le (tangent h q)⟩
    · simp
    · generalize min (X p / fib A p) 0 = t at h
      change |exp t * (1 - t)| ≤ 1
      grw [abs_of_nonneg (mul_nonneg (exp_nonneg _) (by linarith)), one_sub_le_exp_neg, ← exp_add]; simp
    obtain m | m := le_or_gt 0 (X p)
    · simp [W, m, div_nonneg m (z p)]
    · have := not_and.1 k m
      simp [W, m.le, div_nonpos_of_nonpos_of_nonneg m.le (z p)]; field_simp; ring
  let G (p) := (|l| + 1) * fib A p + H p
  have cG : IsConvex G := ((convex_fib A).const_mul (by positivity)).add dom.convex
  replace dW : IsConvex fun p => G p + W p := dW.congr fun p => by simp [G]; ring
  have div : IsDivisor W := (dW.isDivisor.sub cG.isDivisor).congr (by simp)
  have two {K} (c : IsConvex K) : 0 ≤ deg (kl u * cl K * x) ∧ deg (kl u * cl K * x) ≤ η * deg (cl D * cl K * x) := by
    have p (p) := mul_nonneg (z p) (le p).1
    simp only [mul_assoc]
    exact ⟨(n.cons c).nonneg u.divisor p, le_of_abs_le (Made.abs_le (n.cons c) u.divisor v.divisor fun q => (abs_of_nonneg (p q)).trans_le (le q).2)⟩
  have eG : deg (cl D * cl G * x) = deg (cl D * cl H * x) := by
    rw [cl_add, cl_mul]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul, v.eq, smul_zero, zero_add]
  have bW := bound (a := M) (div.sub ((convex_fib A).isDivisor.const_mul (max l 0))) fun p => by
    grw [← hM, ← le_abs_self (_ + _), max_mul_of_nonneg _ _ (z p), zero_mul]
    simp only [W, add_sub_right_comm]
    refine (abs_add_le ..).trans (add_le_add ((abs_max_sub_max_le_abs ..).trans (by simp [X])) ?_)
    rw [abs_mul, abs_exp, abs_of_nonneg (z p)]
    exact mul_le_of_le_one_right (z p) (by simp)
  rw [← mul_assoc, mul_comm _ (cl D), cl_sub, cl_mul] at bW
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smul, v.eq, smul_zero, sub_zero] at bW
  have a := two dW
  have b := two cG
  rw [cl_add] at a
  simp only [mul_add, add_mul, map_add, eG] at a b
  rw [meet_apply, kl_apply s, kl_mul_cl s.divisor (div.const_mul (exp (-l))) fun p k ne => ?_, cl_mul, mul_smul_comm, smul_mul_assoc,
    map_smul, smul_eq_mul, abs_mul, abs_exp, ← mul_assoc, mul_comm]
  · gcongr
    rw [_root_.abs_le]; constructor <;> nlinarith [(le_of_abs_le bW).trans (le_abs_self _), abs_nonneg (M * B)]
  obtain ⟨p₁, p₂, e⟩ := sub p ne
  have eX : X p = fib A p * (l + log (s p)) := by simp only [X, e]; ring
  have m : l + log (s p) ≤ 0 := by linarith [(log_le_iff_le_exp p₁).2 p₂]
  simp [W, eX, k.ne', m, mul_nonpos_of_nonneg_of_nonpos k.le m, exp_add, exp_log p₁, exp_neg]; field_simp

end FormsAsCovers.Infinity.Patch
