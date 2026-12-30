import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Boxes

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open Entropy Real

variable {a E Q : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I] {A Δ : Arr a} {ζ ρ : ℂ}

def err (A : Arr a) : Arr a →ₗ[ℝ] Arr a where
  toFun ω := A * ω - coord ω origin • 1
  map_add' _ _ := by simp [mul_add, add_smul]; abel
  map_smul' _ _ := by simp [smul_sub, mul_smul]

theorem err_apply (A ω : Arr a) : err A ω = A * ω - coord ω origin • 1 := rfl

theorem norm_err_le (A ω : Arr a) : ‖err A ω‖ ≤ (‖A‖ + 1) * ‖ω‖ := by
  grw [err_apply, norm_sub_le, norm_mul_le, norm_smul, norm_one, Real.norm_eq_abs, abs_coord_le]; linarith

theorem coord_monom (ζ : ℂ) : coord (monom ζ : Arr a) origin = 1 := by simp [coord_origin]

theorem err_monom_inv (h : ζ ≠ 0) : err (monom ζ) (monom ζ⁻¹ : Arr a) = 0 := by simp [err_apply, monom_mul_inv h, coord_monom]

theorem err_periodic {q : ℕ} {δ : ℝ} (m : (q : ℝ) • monom ρ ∈ lattice a) (h : ∃ l ∈ lattice a, ‖monom ζ * Δ - l‖ ≤ δ) :
    ∃ l ∈ lattice a, ‖(q : ℝ) • err (monom (ρ * ζ)) Δ - l‖ ≤ q * ((‖(monom ρ : Arr a)‖ + 1) * δ) := by
  obtain ⟨l, mem, h⟩ := h
  refine ⟨(q : ℝ) • err (monom ρ) l, ?_, ?_⟩
  · rw [err_apply, smul_sub, ← smul_mul_assoc]
    refine sub_mem (mul_mem m mem) ?_
    obtain ⟨z, rfl⟩ := mem_lattice.1 mem
    rw [coord_ofInt, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (zsmul_mem (one_mem _) _) _
  · rw [show err (monom (ρ * ζ)) Δ = err (monom ρ) (monom ζ * Δ) by simp [err_apply, monom_mul, mul_assoc], ← smul_sub, ← map_sub, norm_smul]
    grw [norm_err_le, h]; simp

structure IsError (Q : ℕ) (ω : Ω → I → Arr a) (ζ : ℂ) (v : Ω → I → Coord a → ℤ) (r : ℕ → Ω → I → Coord a → ZMod E) : Prop where
  le {s s'} : v s = v s' → ∀ i, ‖err (monom ζ) (ω s i - ω s' i)‖ ≤ 3 / E
  ge {s s' i} : ‖err (monom ζ) (ω s i - ω s' i)‖ ≤ 1 / E → ∀ c, |(v s i c : ℝ) - v s' i c| ≤ 3
  determined {q s s'} : q ∈ Finset.Icc 1 Q → r q s = r q s' → (∀ i, ‖err (monom ζ) (ω s i - ω s' i)‖ ≤ (4 * Q : ℝ)⁻¹) → v s = v s'
  given_le {q} {α : Type} {k : Ω → α} : q ∈ Finset.Icc 1 Q →
    (∀ s s', k s = k s' → ∀ i, ∃ l ∈ lattice a, ‖(q : ℝ) • err (monom ζ) (ω s i - ω s' i) - l‖ ≤ Q / E ^ 2) →
      given (r q) k ≤ Fintype.card I * (Fintype.card (Coord a) * (100 * Q ^ 3 / √E))

theorem logb_le_sqrt {x : ℝ} (p : 0 ≤ x) : logb 2 x ≤ 3 * √x := by
  have := log_le_rpow_div p (half_pos one_pos)
  rw [← sqrt_eq_rpow] at this
  rw [logb, div_le_iff₀ (by positivity)]; nlinarith [log_two_gt_d9, sqrt_nonneg x]

theorem exists_isError [Nonempty Ω] {ω : Ω → I → Arr a} (size : ∀ s i, ‖ω s i‖ ≤ 2 * E) (p : 0 < Q) (l : 4 * Q ≤ E) (A : Arr a) :
    ∃ v r, ∀ ζ, Rounds E A ζ → IsError (E := E) Q ω ζ v r := by
  have Ep : 0 < E := by omega
  have := NeZero.of_pos Ep
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast p
  have l : 4 * (Q : ℝ) ≤ E := by exact_mod_cast l
  choose θ h using fun i c => exists_dither (δ := 2 * Q / E) (fun s => E * coord (err A (ω s i)) c) p (by positivity)
  let X (s i c) := E * coord (err A (ω s i)) c + θ i c
  refine ⟨(⌊X · · ·⌋), fun q s i c => ⌊q * X s i c⌋, fun ζ r => ?_⟩
  have r (s s' i) : ‖err A (ω s i - ω s' i) - err (monom ζ) (ω s i - ω s' i)‖ ≤ 1 / E ^ 2 := by
    convert r.le (by positivity) (size s i) (size s' i) using 2; simp only [err_apply]; ring
  have e (s s' i c) : X s i c - X s' i c = E * coord (err A (ω s i - ω s' i)) c := by simp only [X, map_sub, Pi.sub_apply]; ring
  have bound (s s' i c) : |X s i c - X s' i c| ≤ E * ‖err (monom ζ) (ω s i - ω s' i)‖ + 1 / E := by
    grw [e, abs_mul, abs_coord_le, norm_le_insert' _ (err (monom ζ) (ω s i - ω s' i)), r, Nat.abs_cast]; exact le_of_eq (by field_simp)
  have E1 : 1 / (E : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨fun {s s'} x i => ?_, fun {s s' i} x c => ?_, fun {q s s'} m x y => funext₂ fun i c => ?_, fun {q α k} m x => ?_⟩
  · have : ‖err A (ω s i - ω s' i)‖ ≤ 2 * (1 / E) := norm_le_of_coord fun c => by
      have := (Int.abs_sub_lt_one_of_floor_eq_floor congr($x i c)).le
      rwa [e, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity)] at this
    grw [norm_le_insert (err A (ω s i - ω s' i)), r, this]; field_simp; linarith
  · grw [abs_floor_sub_floor, bound, x, mul_one_div_cancel (by positivity), E1]; norm_num
  · obtain ⟨q1, q2⟩ := Finset.mem_Icc.1 m
    have : ⌊q * X s i c⌋ = ⌊q * X s' i c⌋ := sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 congr($x i c).symm) (by
      refine (Int.cast_lt (R := ℝ)).1 ?_
      push_cast; refine (abs_floor_sub_floor ..).trans_le ?_
      grw [← mul_sub, abs_mul, bound, y, E1, Nat.abs_cast, q2]; field_simp; linarith))
    rw [← Int.natCast_mul_floor_div_cancel (by omega : q ≠ 0), this, Int.natCast_mul_floor_div_cancel (by omega)]
  refine given_pi_le_mul fun i => given_pi_le_mul fun c => (given_le_of_rare (N := E) _ (by linarith) (h i c q m) (fun s s' n _ y => ?_)
    fun _ => ⟨.univ, by simp⟩).trans ?_
  · obtain ⟨_, mem, near⟩ := x s s' y i
    obtain ⟨z, rfl⟩ := mem_lattice.1 mem
    have : |q * X s i c - q * X s' i c - E * z c| ≤ 2 * Q / E := by
      calc _ = E * |coord ((q : ℝ) • err A (ω s i - ω s' i)) c - coord (ofInt z) c| := by
            rw [← mul_sub, e, mul_left_comm, ← mul_sub, abs_mul, map_smul]; simp only [Nat.abs_cast, coord_ofInt, Pi.smul_apply, smul_eq_mul]
        _ ≤ _ := by
            grw [coord_sub_le, norm_sub_le_norm_sub_add_norm_sub _ ((q : ℝ) • err (monom ζ) (ω s i - ω s' i)), near, ← smul_sub, norm_smul, r,
              Real.norm_natCast, (Finset.mem_Icc.1 m).2]
            exact le_of_eq (by field_simp; norm_num)
    have n (m : ℤ) : 2 * Q / E < |q * X s i c - m| := not_le.1 fun l => n ⟨m, l⟩
    have u := n ⌊q * X s i c⌋; have v := n (⌊q * X s i c⌋ + 1)
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))] at u
    push_cast at v; rw [abs_of_neg (sub_neg.2 (Int.lt_floor_add_one _))] at v
    have : ⌊q * X s' i c⌋ = ⌊q * X s i c⌋ - E * z c := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith [abs_le.1 this])
    simp [this]
  · obtain ⟨y, yp, e⟩ : ∃ y > (0 : ℝ), E = y ^ 2 := ⟨√E, by positivity, by simp⟩
    have Q3 := one_le_pow₀ Q1 (n := 3)
    have : √(12 * Q ^ 2 * (2 * Q / E)) ≤ 5 * Q ^ 3 / y := sqrt_le_iff.2 ⟨by positivity, by rw [e]; field_simp; linarith⟩
    grw [this, logb_le_sqrt (by simp), e, sqrt_sq yp.le]; field_simp; norm_num

end FiniteCoverTheory.Cost.Tests
