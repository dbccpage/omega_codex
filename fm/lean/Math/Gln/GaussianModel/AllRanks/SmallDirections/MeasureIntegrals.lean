import Gln.GaussianModel.AllRanks.SmallDirections.Norm
import Gln.GaussianModel.AllRanks.SmallDirections.IntegerCubes

noncomputable section

namespace Grand.Scalar

open Finset Filter Topology 𝔸 Test

variable {n N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : (Fin n → 𝔸) → ℝ} {a c d R : ℝ} {x : Fin n → 𝔸}

theorem mem_box : x ∈ box n R N ↔ ‖real x‖ ≤ R ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ := .rfl

@[simp] theorem neg_mem_box : -x ∈ box n R N ↔ x ∈ box n R N := by simp [mem_box]

theorem abs_le_of_mem_box (h : x ∈ box n R N) (i) : |(x i).1| ≤ R := (PiLp.norm_apply_le (real x) i).trans h.1

open Classical in
def major (N : ℕ) (x : Fin n → 𝔸) : ℝ := if finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ then weight x else 0

theorem major_nonneg (N) (x : Fin n → 𝔸) : 0 ≤ major N x := by classical exact ite_nonneg (weight_pos x).le le_rfl

theorem Lives.norm_le {φ : Test (Fin n) E} (h : Lives N φ) (x) : ‖φ x‖ ≤ decay φ * major N x := by
  rw [major]; split_ifs with m
  exacts [norm_le_decay φ x, by simp [not_imp_comm.1 (h x) m]]

theorem lives_hat {φ : Test (Fin n) ℝ} (h : φ.level ∣ N) (z : N ≠ 0) : Lives N (hat φ) :=
  lives ((level_transform_dvd _).trans (HasLevel.dvd ((hasLevel_iff.2 ⟨z, h⟩).map Complex.ofReal rfl))) z

open Classical in
theorem sum_major_le (n : ℕ) : ∃ A > 0, ∀ {β : Type} (s : Finset β) (m : β → ℝ) (x : β → Fin n → 𝔸) (N : ℕ) (c : ℝ), (∀ i, 0 ≤ m i) →
    (∀ R ≥ 1, ∑ i ∈ s with x i ∈ box n R N, m i ≤ c * (R ^ n * R ^ (1 / 4 : ℝ))) → ∑ i ∈ s, m i * major N (x i) ≤ A * c := by
  obtain ⟨A, p, h⟩ := sum_rpow_le (a := n + 1 / 4) (b := n + 1 / 2) (by positivity) (by norm_num)
  refine ⟨A, p, fun s m x N c z l => ?_⟩
  simp only [major, mul_ite, mul_zero, ← sum_filter]
  refine h _ m (‖real <| x ·‖) c z (by simp) fun R r => ?_
  rw [Real.rpow_add (by linarith), Real.rpow_natCast, filter_filter]
  convert l R r using 3; exact and_comm

namespace Spread

theorem nonneg (h : Spread f c) : 0 ≤ c := by simpa using h (∅ : Finset Unit) 0 0 (by simp) fun R r N _ => by simp; positivity

theorem mono (h : Spread g c) (l : ∀ x, f x ≤ g x) (k : c ≤ d) : Spread f d := fun _ s m x p b =>
  (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (l _) (p a)).trans ((h s m x p b).trans k)

protected theorem add (h : Spread f c) (k : Spread g d) : Spread (fun x => f x + g x) (c + d) := fun _ s m x p b => by
  simpa only [mul_add, sum_add_distrib] using add_le_add (h s m x p b) (k s m x p b)

theorem const_mul (h : Spread f c) (z : 0 ≤ a) : Spread (fun x => a * f x) (a * c) := fun _ s m x p b => by
  simpa only [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (h s m x p b) z

protected theorem sum {I : Type*} {t : Finset I} {f : I → (Fin n → 𝔸) → ℝ} {c : I → ℝ} (h : ∀ i ∈ t, Spread (f i) (c i)) :
    Spread (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, c i) := fun _ s m x p b => by
  simp only [mul_sum]; rw [sum_comm]; exact sum_le_sum fun i k => h i k s m x p b

theorem of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {F : I → (Fin n → 𝔸) → ℝ} {C : I → ℝ} (h : ∀ᶠ i in l, Spread (F i) (C i))
    (t : ∀ x, Tendsto (F · x) l (𝓝 (f x))) (u : Tendsto C l (𝓝 c)) : Spread f c := fun _ s m x p b =>
  le_of_tendsto_of_tendsto (tendsto_finsetSum s fun a _ => (t (x a)).const_mul (m a)) u (h.mono fun _ h => h s m x p b)

theorem of_hasSum {I : Type*} {F : I → (Fin n → 𝔸) → ℝ} {C : I → ℝ} (h : ∀ i, Spread (F i) (C i)) (t : ∀ x, HasSum (F · x) (f x)) (u : HasSum C c) :
    Spread f c := of_tendsto (l := atTop) (.of_forall fun s : Finset I => .sum (t := s) fun i _ => h i) t u

theorem comp_neg (h : Spread f c) : Spread (fun x => f (-x)) c := fun _ s m x p b => h s m (-x ·) p (by convert b using 7; exact neg_mem_box)

protected theorem box (r : 1 ≤ R) (z : N ≠ 0) : Spread ((box n R N).indicator 1) ((R * N) ^ n) := fun _ s m x _ b => by
  simpa [Set.indicator, sum_filter] using b R r N z

open Classical in
theorem le (h : Spread f c) {β : Type} (s : Finset β) {m : β → ℝ} (x : β → Fin n → 𝔸) (p : ∀ i, 0 ≤ m i) (z : 0 < a)
    (b : ∀ R ≥ 1, ∀ N ≠ 0, ∑ i ∈ s with x i ∈ box n R N, m i ≤ a * (R * N) ^ n) : ∑ i ∈ s, m i * f (x i) ≤ a * c := by
  simpa only [div_mul_eq_mul_div, ← sum_div, div_le_iff₀' z] using
    h s (m · / a) x (fun i => div_nonneg (p i) z.le) (by simpa only [← sum_div, div_le_iff₀' z])

variable (n) in
protected theorem major : ∃ A > 0, ∀ N : ℕ, N ≠ 0 → Spread (major (n := n) N) (A * N ^ n) := by
  obtain ⟨A, p, h⟩ := sum_major_le n
  refine ⟨A, p, fun N z _ s m x p b => h s m x N _ p fun R r => (b R r N z).trans ?_⟩
  grw [← Real.one_le_rpow r (by norm_num)]; simp [mul_pow, mul_comm]

end Spread

end Grand.Scalar
