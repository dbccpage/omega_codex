import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length

namespace FormsAsCovers.Infinity.True.Single

open Finset Filter Topology Real
open Newton (tw)
open FormsAsCovers.Infinity.Norm (Size)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {δ B : ℝ} {node : ι → ℝ} {κ : ι → ℝ → ℝ}

structure IsStencil (δ B : ℝ) (node : ι → ℝ) (κ : ι → ℝ → ℝ) : Prop where
  smooth (i : ι) : ContDiff ℝ ∞ (κ i)
  near (i : ι) (k : ℕ) (t : ℝ) : iteratedDeriv k (κ i) t ≠ 0 → |node i - t| ≤ 2 * δ
  le (k : Fin 3) (t : ℝ) : ∑ i, |iteratedDeriv k (κ i) t| ≤ B / δ ^ k.1
  moment (k r : Fin 3) {t : ℝ} : |t| ≤ 81 → ∑ i, iteratedDeriv k (κ i) t * (node i - t) ^ r.1 = if r = k then r.1.factorial else 0

theorem exists_stencil : ∃ B > 0, ∀ δ > 0, ∃ (ι : Type) (_ : Fintype ι) (node : ι → ℝ) (κ : _), IsStencil δ B node κ := by
  let L (i : Fin 3) (s : ℝ) := ![0, 1, 0] i + ![-2⁻¹, 0, 2⁻¹] i * s + ![2⁻¹, -1, 2⁻¹] i * s ^ 2
  let K i (s : ℝ) := (smoothTransition (s + 1) - smoothTransition s) * L i s
  have smooth i : ContDiff ℝ ∞ (K i) := ((smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub smoothTransition.contDiff).mul (by fun_prop)
  have zero i k {s : ℝ} (far : 1 < |s|) : iteratedDeriv k (K i) s = 0 := by
    refine (EventuallyEq.iteratedDeriv_eq k (g := fun _ => 0) (((continuous_abs.tendsto s).eventually_const_lt far).mono fun s far => ?_)).trans (by simp)
    obtain l | l := lt_abs.1 far
    · simp [K, smoothTransition.one_of_one_le l.le, smoothTransition.one_of_one_le (show 1 ≤ s + 1 by linarith)]
    simp [K, smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith), smoothTransition.zero_of_nonpos (show s + 1 ≤ 0 by linarith)]
  obtain ⟨B, pB, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun k : Fin 3 =>
    (((smooth i).continuous_iteratedDeriv k (mod_cast le_top)).bounded_above_of_compact_support (.intro (isCompact_closedBall 0 1) fun s m => zero i k (by simpa using m))).elim
      fun C l => (eventually_ge_atTop C).mono fun B big s => (l s).trans big)).exists
  refine ⟨9 * B, by positivity, fun δ pδ => ?_⟩
  obtain ⟨J, big⟩ := exists_nat_ge (200 / δ + 1)
  have der i k (c t : ℝ) : iteratedDeriv k (fun t => K i ((t + 100) / δ - c)) t = iteratedDeriv k (K i) ((t + 100) / δ - c) / δ ^ k := by
    simp only [div_eq_inv_mul]
    rw [iteratedDeriv_comp_add_const k fun t => K i (δ⁻¹ * t - c), iteratedDeriv_comp_const_mul (f := fun t => K i (t - c))
      (((smooth i).comp (contDiff_id.sub contDiff_const)).of_le (mod_cast le_top)), iteratedDeriv_comp_sub_const, inv_pow]
  have diff i (c : ℝ) : ContDiff ℝ ∞ fun t => K i ((t + 100) / δ - c) := (smooth i).comp (by fun_prop)
  refine ⟨Fin J × Fin 3, inferInstance, fun a => δ * (a.1 + a.2 - 1) - 100, fun a t => K a.2 ((t + 100) / δ - a.1), fun _ => diff .., fun a k t ne => ?_, fun k t => ?_,
    fun k r t small => ?_⟩
  · have := abs_le.1 (not_lt.1 (mt (zero a.2 k (s := (t + 100) / δ - a.1)) fun z => ne (by rw [der, z, zero_div])))
    have top : (a.2 : ℝ) ≤ 2 := mod_cast a.2.is_le
    rw [show δ * (a.1 + a.2 - 1) - 100 - t = (a.2 - 1 - ((t + 100) / δ - a.1)) * δ by field_simp; ring, abs_mul, abs_of_pos pδ]
    gcongr; exact abs_le.2 ⟨by linarith [a.2.1.cast_nonneg (α := ℝ), this.2], by linarith [this.1]⟩
  · simp only [der, abs_div, abs_of_pos (pow_pos pδ _), ← sum_div, Fintype.sum_prod_type_right]
    generalize (t + 100) / δ = u
    gcongr
    refine (sum_le_card_nsmul _ _ (3 * B) fun i _ => ?_).trans (by simp; linarith)
    rw [← sum_filter_of_ne (p := fun c : Fin J => |u - c| ≤ 1) fun c _ ne => not_lt.1 fun l => ne (by rw [zero i k l, abs_zero])]
    grw [sum_le_card_nsmul _ (fun c : Fin J => |iteratedDeriv k (K i) (u - c)|) B fun _ _ => le i k _, nsmul_eq_mul, card_le_card_of_injOn (t := Icc (⌊u⌋ - 1) (⌊u⌋ + 1)) (fun c : Fin J => (c : ℤ))
      (fun c m => ?_) fun _ _ _ _ e => Fin.ext (by simpa using e)]
    · rw [Int.card_Icc, show ⌊u⌋ + 1 + 1 - (⌊u⌋ - 1) = 3 by ring]; simp
    have := abs_le.1 (mem_filter.1 m).2
    exact mem_Icc.2 ⟨sub_le_iff_le_add.2 (Int.floor_le_iff.2 (by push_cast; linarith [this.2])), sub_le_iff_le_add.1 (Int.le_floor.2 (by push_cast; linarith [this.1]))⟩
  have exact : (fun s => ∑ a : Fin J × Fin 3, K a.2 ((s + 100) / δ - a.1) * (δ * (a.1 + a.2 - 1) - 100 - t) ^ r.1) =ᶠ[𝓝 t] fun s => (s - t) ^ r.1 := by
    filter_upwards [(continuous_abs.tendsto t).eventually_le_const (u := 100) (by linarith)] with s near
    obtain ⟨u, rfl⟩ : ∃ u, δ * u - 100 = s := ⟨(s + 100) / δ, by field_simp; ring⟩
    rw [abs_le] at near
    have step (c : ℕ) : ∑ i : Fin 3, K i (u - c) * (δ * (c + i - 1) - 100 - t) ^ r.1 =
        (smoothTransition (u - c + 1) - smoothTransition (u - (c + 1 : ℕ) + 1)) * (δ * u - 100 - t) ^ r.1 := by
      rw [show u - (c + 1 : ℕ) + 1 = u - c by push_cast; ring]; fin_cases r <;> simp [Fin.sum_univ_three, K, L] <;> ring
    simp only [sub_add_cancel, mul_div_cancel_left₀ _ pδ.ne', Fintype.sum_prod_type, step, ← sum_mul]
    rw [Fin.sum_univ_eq_sum_range fun c => smoothTransition (u - c + 1) - smoothTransition (u - (c + 1 : ℕ) + 1), sum_range_sub' fun c : ℕ => smoothTransition (u - c + 1),
      smoothTransition.one_of_one_le (by simp; nlinarith [near.1]), smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀' pδ).2 (show δ * u ≤ 200 by linarith [near.2])])]
    simp
  have := exact.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_sum fun _ _ => (((diff ..).mul contDiff_const).of_le (mod_cast le_top)).contDiffAt, iteratedDeriv_comp_sub_const k (· ^ r.1)] at this
  simp only [iteratedDeriv_mul_const_field] at this
  rw [this]; fin_cases k <;> fin_cases r <;> simp [-pow_one, -pow_zero] <;> simp

variable {n d : ℕ} {S : Set (Idx n → ℂ)}

theorem size_sum {J : Type} {v : J → ExteriorFockSpace (Idx n)} {c : J → ℝ} (h : ∀ j, Size S d (v j) (c j)) (t : Finset J) : Size S d (∑ j ∈ t, v j) (∑ j ∈ t, c j) := by
  induction t using Finset.cons_induction with
  | empty => exact .zero
  | cons j _ _ i => rw [sum_cons, sum_cons]; exact (h j).plus i

def corner (node : ι → ℝ) (i : ι × ι) : ℂ := ⟨node i.1, node i.2⟩

noncomputable def gridWeight (κ : ι → ℝ → ℝ) (k l : ℕ) (i : ι × ι) (w : ℂ) : ℝ := iteratedDeriv k (κ i.1) w.re * iteratedDeriv l (κ i.2) w.im

theorem IsStencil.close (h : IsStencil δ B node κ) {k l i w} (ne : gridWeight κ k l i w ≠ 0) : ‖corner node i - w‖ ≤ 4 * δ :=
  (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h.near _ _ _ (left_ne_zero_of_mul ne)) (h.near _ _ _ (right_ne_zero_of_mul ne))).trans (by linarith))

theorem IsStencil.size (h : IsStencil δ B node κ) (pos : 0 < δ) (one : δ ≤ 1) {w : ℂ} (small : ‖w‖ ≤ 81) {v : ι × ι → ExteriorFockSpace (Idx n)} {c : Fin 3 → Fin 3 → _} {K} (pK : 0 ≤ K)
    (rest : ∀ i, letI u := corner node i - w; ‖u‖ ≤ 4 * δ → Size S d (v i - ∑ r, ∑ s, ((u.re ^ r.1 * u.im ^ s.1 : ℝ) : ℂ) • c r s) (K * δ ^ 3)) (k l : Fin 3)
    (le : k.1 + l ≤ 2) : Size S d (∑ i, (gridWeight κ k l i w : ℂ) • v i - (k.1.factorial * l.1.factorial : ℂ) • c k l) (B ^ 2 * K * δ) := by
  have moment (r s : Fin 3) : ∑ i, gridWeight κ k l i w * ((corner node i - w).re ^ r.1 * (corner node i - w).im ^ s.1) =
      (if r = k then r.1.factorial else 0 : ℕ) * (if s = l then s.1.factorial else 0 : ℕ) := by
    rw [← h.moment k r ((Complex.abs_re_le_norm w).trans small), ← h.moment l s ((Complex.abs_im_le_norm w).trans small), sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  have total : ∑ i, (gridWeight κ k l i w : ℂ) • ∑ r, ∑ s, (((corner node i - w).re ^ r.1 * (corner node i - w).im ^ s.1 : ℝ) : ℂ) • c r s =
      (k.1.factorial * l.1.factorial : ℂ) • c k l := by
    simp only [smul_sum, sum_comm (s := (univ : Finset (ι × ι))), smul_smul, ← sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, moment]
    simp [apply_ite Complex.ofReal]
  rw [← total, ← sum_sub_distrib]
  refine (size_sum (c := fun i => |gridWeight κ k l i w| * (K * δ ^ 3)) (fun i => ?_) _).of_le ?_
  · by_cases z : gridWeight κ k l i w = 0
    · simpa [z] using Size.zero
    simpa only [smul_sub, Complex.norm_real] using! (rest i (h.close z)).smul (gridWeight κ k l i w)
  simp only [← sum_mul, gridWeight, abs_mul]
  rw [Fintype.sum_prod_type, ← sum_mul_sum univ univ (fun i => |iteratedDeriv k (κ i) w.re|) fun i => |iteratedDeriv l (κ i) w.im|]
  grw [mul_le_mul (h.le k _) (h.le l _) (by positivity) (le_trans (by positivity) (h.le k w.re)), div_mul_div_comm, ← pow_add, ← sq, ← pow_le_pow_of_le_one pos.le one le]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Infinity.True.Single
