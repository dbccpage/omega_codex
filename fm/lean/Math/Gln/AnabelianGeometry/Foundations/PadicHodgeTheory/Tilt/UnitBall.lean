import Mathlib
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TiltConstruction
variable (C : Type) [NormedField C] [IsUltrametricDist C]

def ball : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable {C}

theorem ball_mem {x : C} : x ∈ ball C ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem ball_norm (x : ball C) : ‖(x : C)‖ ≤ 1 := x.2

variable {l : ℕ} (hl1 : 1 < l) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹)
include hl1 hl

theorem ball_span_pow (n : ℕ) (x : ball C) :
    x ∈ Ideal.span {(l : ball C)} ^ n ↔ ‖(x : C)‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
  have hl0 : (l : C) ≠ 0 := by
    intro h; rw [h, norm_zero] at hl
    have : (0 : ℝ) < (l : ℝ)⁻¹ := by positivity
    linarith
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have := ball_norm a
    push_cast
    rw [norm_mul, norm_pow, hl, inv_pow]
    calc ‖(a : C)‖ * ((l : ℝ) ^ n)⁻¹ ≤ 1 * ((l : ℝ) ^ n)⁻¹ := by gcongr
      _ = _ := one_mul _
  · intro h
    refine ⟨⟨(x : C) / (l : C) ^ n, ?_⟩, ?_⟩
    · rw [ball_mem, norm_div, norm_pow, hl, inv_pow, div_le_one (by positivity)]
      exact h
    · apply Subtype.ext
      push_cast
      field_simp

theorem ball_smod (n : ℕ) (x y : ball C) :
    x ≡ y [SMOD (Ideal.span {(l : ball C)} ^ n • ⊤ : Submodule (ball C) (ball C))] ↔
      ‖(x : C) - y‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ball_span_pow hl1 hl]
  push_cast; rfl

theorem ball_complete [CompleteSpace C] : IsAdicComplete (Ideal.span {(l : ball C)}) (ball C) := by
  have hb : Tendsto (fun n : ℕ => ((l : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have : (1:ℝ) < l := by exact_mod_cast hl1
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt this)
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · have h : ∀ n : ℕ, ‖(x : C)‖ ≤ ((l : ℝ) ^ n)⁻¹ := fun n => by
      have := (ball_smod hl1 hl n x 0).1 (hx n); simpa using this
    have : ‖(x : C)‖ = 0 := le_antisymm (ge_of_tendsto' hb h) (norm_nonneg _)
    exact Subtype.ext (by simpa using this)
  · have hd : ∀ m n, m ≤ n → ‖(f m : C) - f n‖ ≤ ((l : ℝ) ^ m)⁻¹ := fun m n h =>
      (ball_smod hl1 hl m _ _).1 (hf h)
    have hc : CauchySeq fun n => (f n : C) := by
      refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ((l : ℝ) ^ N)⁻¹) (fun n m N hn hm => ?_) ?_
      · rw [dist_eq_norm]
        calc ‖(f n : C) - f m‖ = ‖((f N : C) - f m) - ((f N : C) - f n)‖ := by congr 1; ring
          _ ≤ ‖(f N : C) - f m‖ + ‖(f N : C) - f n‖ := norm_sub_le _ _
          _ ≤ _ := by linarith [hd N m hm, hd N n hn]
      · simpa using hb.const_mul 2
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLb : ‖L‖ ≤ 1 :=
      le_of_tendsto' ((continuous_norm.tendsto L).comp hL) fun n => ball_norm (f n)
    refine ⟨⟨L, hLb⟩, fun n => (ball_smod hl1 hl n _ _).2 ?_⟩
    have ht : Tendsto (fun k => ‖(f n : C) - f k‖) atTop (𝓝 ‖(f n : C) - L‖) :=
      ((continuous_norm.tendsto _).comp (tendsto_const_nhds.sub hL))
    exact le_of_tendsto ht (eventually_atTop.2 ⟨n, fun k hk => hd n k hk⟩)

theorem ball_not_unit : ¬ IsUnit (l : ball C) := by
  intro h
  obtain ⟨u, hu⟩ := h
  have h1 := congrArg (fun x : ball C => ‖(x : C)‖) (u.mul_inv)
  have h2 := ball_norm (↑u⁻¹ : ball C)
  rw [Subring.coe_mul, norm_mul, hu] at h1
  push_cast at h1
  rw [hl] at h1
  have : (1:ℝ) < l := by exact_mod_cast hl1
  have h3 : (l:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
  have h4 : (l:ℝ)⁻¹ * ‖((↑u⁻¹ : ball C) : C)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h2) h3
  simp at h1 h4
  linarith

end PadicSections.G.TiltConstruction
