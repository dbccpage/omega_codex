import Gln.GaussianModel.AllRanks.Limit.Defs

namespace Grand.HodgeSignConclusion

open Limit

variable {P ι κ : Type} [Divisors P] {R : ι → ℝ} {S S' : ι → Set P} {u v w w' : ι → P → ℝ} {c : ι → ℝ}

def Thin (R : ι → ℝ) (S : ι → Set P) (w u : ι → P → ℝ) : Prop :=
  ∃ J ε : ι → ℝ, Bounded R J ∧ Negligible R ε ∧ (∀ i, 1 ≤ J i) ∧ (∀ i, 0 ≤ ε i) ∧ ∀ i, ∀ p ∈ S i, |u i p| ≤ J i * |w i p| + ε i * majorant p

abbrev all : ι → Set P := fun _ => Set.univ

namespace Thin

theorem intro {J ε : ι → ℝ} (hJ : Bounded R J) (hε : Negligible R ε) (h : ∀ i, ∀ p ∈ S i, |u i p| ≤ J i * w i p + ε i * majorant p) : Thin R S w u := by
  refine ⟨fun i => big (J i), fun i => |ε i|, hJ.big, hε.abs, fun _ => one_le_big _, fun _ => abs_nonneg _, fun i p hp => (h i p hp).trans (add_le_add ?_ ?_)⟩
  · exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_le_big _)
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (majorant_pos p).le

theorem of_le_mul {J : ι → ℝ} (hJ : Bounded R J) (h : ∀ i, ∀ p ∈ S i, |u i p| ≤ J i * w i p) : Thin R S w u :=
  intro hJ Negligible.zero (by simpa using h)

theorem of_le (h : ∀ i, ∀ p ∈ S i, |u i p| ≤ w i p) : Thin R S w u := of_le_mul (.const 1) (by simpa using h)

theorem of_nonneg (h0 : ∀ i p, 0 ≤ u i p) (h : ∀ i p, u i p ≤ w i p) : Thin R S w u := of_le fun i p _ => (abs_of_nonneg (h0 i p)).trans_le (h i p)

theorem of_eq_zero (h : ∀ i, ∀ p ∈ S i, u i p = 0) : Thin R S w u := of_le_mul (.const 0) (by simpa using h)

theorem zero : Thin R S w fun _ _ => 0 := of_eq_zero fun _ _ _ => rfl

theorem refl : Thin R S w w := ⟨fun _ => 1, fun _ => 0, .const _, .zero, by simp, by simp, by simp⟩

theorem of_abs_le (hv : Thin R S w v) (h : ∀ i, ∀ p ∈ S i, |u i p| ≤ |v i p|) : Thin R S w u := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := hv
  exact ⟨J, ε, a, b, c, d, fun i p hp => (h i p hp).trans (e i p hp)⟩

theorem le (hv : Thin R S w v) (h : ∀ i, ∀ p ∈ S i, |u i p| ≤ v i p) : Thin R S w u := hv.of_abs_le fun i p hp => (h i p hp).trans (le_abs_self _)

theorem congr_on (hv : Thin R S w v) (h : ∀ i, ∀ p ∈ S i, u i p = v i p) : Thin R S w u := hv.of_abs_le fun i p hp => by rw [h i p hp]

theorem congr (hv : Thin R S w v) (h : ∀ i p, u i p = v i p := by intros; ring) : Thin R S w u := hv.congr_on fun i p _ => h i p

theorem mono (hu : Thin R S' w u) (h : ∀ i, S i ⊆ S' i) : Thin R S w u := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := hu
  exact ⟨J, ε, a, b, c, d, fun i p hp => e i p (h i hp)⟩

theorem on (hu : Thin R all w u) : Thin R S w u := hu.mono fun _ => Set.subset_univ _

protected theorem abs (hu : Thin R S w u) : Thin R S w fun i p => |u i p| := hu.of_abs_le (by simp)

theorem neg (hu : Thin R S w u) : Thin R S w fun i p => -u i p := hu.of_abs_le (by simp)

theorem add (hu : Thin R S w u) (hv : Thin R S w v) : Thin R S w fun i p => u i p + v i p := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := hu
  obtain ⟨J', ε', a', b', c', d', e'⟩ := hv
  exact ⟨_, _, a.add a', b.add b', fun i => by linarith [c i, c' i], fun i => add_nonneg (d i) (d' i),
    fun i p hp => (abs_add_le _ _).trans (by linarith [e i p hp, e' i p hp])⟩

theorem sub (hu : Thin R S w u) (hv : Thin R S w v) : Thin R S w fun i p => u i p - v i p := (hu.add hv.neg).congr

theorem trans (hu : Thin R S v u) (hv : Thin R S w v) : Thin R S w u := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := hu
  obtain ⟨J', ε', a', b', c', d', e'⟩ := hv
  refine ⟨_, _, a.mul a', b.add (a.mul_negligible b'), fun i => one_le_mul_of_one_le_of_one_le (c i) (c' i),
    fun i => by nlinarith [c i, d i, d' i], fun i p hp => ?_⟩
  linarith [e i p hp, mul_le_mul_of_nonneg_left (e' i p hp) (zero_le_one.trans (c i))]

theorem smul (hu : Thin R S w u) (hc : Bounded R c) : Thin R S w fun i p => c i * u i p :=
  (of_le_mul hc.abs fun i p _ => (abs_mul (c i) (u i p)).le).trans hu.abs

theorem of_zero (hu : Thin R S 0 u) : Thin R S w u := hu.trans zero

protected theorem max (hu : Thin R S w u) (hv : Thin R S w v) : Thin R S w fun i p => max (u i p) (v i p) :=
  (hu.abs.add hv.abs).le fun i p _ => by rcases max_choice (u i p) (v i p) with h | h <;> simp [h]

protected theorem min (hu : Thin R S w u) (hv : Thin R S w v) : Thin R S w fun i p => min (u i p) (v i p) :=
  (hu.abs.add hv.abs).le fun i p _ => by rcases min_choice (u i p) (v i p) with h | h <;> simp [h]

theorem union (h : Thin R S w u) (h' : Thin R S' w u) : Thin R (fun i => S i ∪ S' i) w u := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := h
  obtain ⟨J', ε', a', b', c', d', e'⟩ := h'
  refine ⟨_, _, a.max a', b.max b', fun i => le_max_of_le_left (c i), fun i => le_max_of_le_left (d i), fun i p hp => ?_⟩
  have := (majorant_pos p).le
  rcases hp with hp | hp
  · exact (e i p hp).trans (by gcongr <;> simp)
  · exact (e' i p hp).trans (by gcongr <;> simp)

theorem comp (hu : Thin R S w u) (e : κ → ι) : Thin (fun k => R (e k)) (fun k => S (e k)) (fun k => w (e k)) fun k => u (e k) := by
  obtain ⟨J, ε, a, b, c, d, h⟩ := hu
  exact ⟨_, _, a.comp e, b.comp e, fun _ => c _, fun _ => d _, fun _ => h _⟩

theorem move (hu : Thin R S w u) {f : P → P} (hf : ∃ M, ∀ p, majorant (f p) ≤ M * majorant p) :
    Thin R (fun i => f ⁻¹' S i) (fun i p => w i (f p)) fun i p => u i (f p) := by
  obtain ⟨J, ε, a, b, c, d, h⟩ := hu
  obtain ⟨M, hM⟩ := hf
  refine (intro a (b.mul_bounded (.const M)) fun i p hp => ?_).trans refl.abs
  linarith [h i _ hp, mul_le_mul_of_nonneg_left (hM p) (d i)]

theorem excess (hu : Thin R S (fun i p => w i p + w' i p) u) (h0 : ∀ i p, 0 ≤ w' i p) :
    ∃ J : ι → ℝ, Bounded R J ∧ (∀ i, 1 ≤ J i) ∧ Thin R S w fun i p => Max.max (|u i p| - J i * w' i p) 0 := by
  obtain ⟨J, ε, a, b, c, d, e⟩ := hu
  refine ⟨J, a, c, J, ε, a, b, c, d, fun i p hp => ?_⟩
  have h1 := zero_le_one.trans (c i)
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (w i p) (w' i p)) h1
  rw [abs_of_nonneg (h0 i p)] at h2
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [e i p hp]) (add_nonneg (by positivity) (mul_nonneg (d i) (majorant_pos p).le))

theorem excess' (hu : Thin R S w u) (h0 : ∀ i p, 0 ≤ w i p) :
    ∃ J : ι → ℝ, Bounded R J ∧ (∀ i, 1 ≤ J i) ∧ Thin R S 0 fun i p => Max.max (|u i p| - J i * w i p) 0 :=
  excess (by simpa using hu) h0

end Thin

theorem thin_zero_iff : Thin R S 0 u ↔ NegligibleOn R S u :=
  ⟨fun ⟨_, ε, _, b, _, _, e⟩ => ⟨ε, b, by simpa using e⟩, fun ⟨_, b, e⟩ => .intro (.const 0) b (by simpa using e)⟩

theorem thin_all_zero_iff : Thin R all 0 u ↔ NegligibleSize R u := by simp [thin_zero_iff, NegligibleOn, NegligibleSize, SizeLE]

theorem thin_majorant_iff : Thin R all (fun _ => majorant) u ↔ BoundedSize R u := by
  refine ⟨fun ⟨J, ε, a, b, _, _, e⟩ => ⟨_, a.add b.bounded, fun i p => ?_⟩, fun ⟨_, a, e⟩ => .of_le_mul a fun i p _ => e i p⟩
  simpa [abs_of_pos (majorant_pos p), add_mul] using e i p trivial

section

variable {A : ι → Type} [∀ i, Fintype (A i)] {E : Type} [SeminormedAddCommGroup E] {f : (Σ i, A i) → E} (hA : Bounded R fun i => (Fintype.card (A i) : ℝ))
include hA

theorem bounded_fibre (h : Bounded (fun a : Σ i, A i => R a.1) f) : Bounded R fun i => ∑ a, f ⟨i, a⟩ := by
  obtain ⟨C, h⟩ := h
  refine (hA.mul (Bounded.self.big.pow C)).of_le fun i => (norm_sum_le_of_le _ fun a _ => h ⟨i, a⟩).trans ?_
  simp

theorem negligible_fibre (h : Negligible (fun a : Σ i, A i => R a.1) f) : Negligible R fun i => ∑ a, f ⟨i, a⟩ := fun K => by
  obtain ⟨C, hC⟩ := hA.exists_le
  obtain ⟨M, hM⟩ := h (C + K)
  refine ⟨|M|, fun i => ?_⟩
  have hp := big_pos (R i)
  have h1 (a) : ‖f ⟨i, a⟩‖ ≤ |M| / big (R i) ^ (C + K) := (le_div_iff₀' (by positivity)).2 ((hM ⟨i, a⟩).trans (le_abs_self _))
  grw [norm_sum_le_of_le _ fun a _ => h1 a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC i]
  exact le_of_eq (by field_simp; ring)

theorem Thin.fibre {u : (Σ i, A i) → P → ℝ} (h : Thin (fun a : Σ i, A i => R a.1) (fun a => S a.1) (fun a => w a.1) u) :
    Thin R S w fun i p => ∑ a, u ⟨i, a⟩ p := by
  obtain ⟨J, ε, a, b, -, -, e⟩ := h
  refine (intro (bounded_fibre hA a) (negligible_fibre hA b) fun i p hp => ?_).trans refl.abs
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => e ⟨i, a⟩ p hp)

end

end Grand.HodgeSignConclusion
