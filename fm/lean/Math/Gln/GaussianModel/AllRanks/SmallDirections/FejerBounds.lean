import Gln.GaussianModel.AllRanks.SmallDirections.FejerSieve
import Gln.GaussianModel.AllRanks.SmallDirections.IntegerCubes

noncomputable section

namespace Grand

open NumberField Real Finset Weil Scalar
open scoped BigOperators FourierTransform

theorem Scalar.posLog_le_self {x : ℝ} (h : 0 ≤ x) : log⁺ x ≤ x := max_le h (log_le_self h)

theorem Scalar.posLog_mono {x y : ℝ} (p : 0 ≤ x) (h : x ≤ y) : log⁺ x ≤ log⁺ y := by
  obtain rfl | p := p.eq_or_lt
  · simp [posLog_nonneg]
  · exact max_le_max le_rfl (log_le_log p h)

theorem Scalar.posLog_of_one_le {x : ℝ} (h : 1 ≤ x) : log⁺ x = log x := max_eq_right (log_nonneg h)

namespace SmallDir

variable {n : ℕ} {C X Y R : ℝ} {K : Type} [Field K] [NumberField K] (S : SmallDir n C X K) {b : K}

include S in
theorem pos : 0 < X := one_pos.trans_le S.one_le

def int : (Fin n → ℤ) →+ K := S.site.toAddMonoidHom.comp ((Int.castAddHom ℚ).compLeft _)

theorem int_eq (t) : S.int t = S.site fun i => t i := rfl

theorem int_mem_members (t) : S.int t ∈ S.members := S.site_mem t

theorem int_injective (h : Function.Injective S.site) : Function.Injective S.int := h.comp (Int.cast_injective.comp_left)

theorem house_int_le (t) : house (S.int t) ≤ exp C * (‖t‖ / X) := (S.house_le _).trans_eq (by simp only [Pi.norm_def]; congr 4)

theorem posLog_int_le {t} (h : ‖t‖ ≤ R * X) : log⁺ (house (S.int t)) ≤ C + log⁺ R := by
  grw [posLog_mono (house_nonneg _) ((S.house_int_le t).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ S.pos).2 h) (exp_nonneg C))), posLog_mul,
    posLog_of_one_le (one_le_exp S.const_nonneg), log_exp]

theorem posLog_add_le (b : K) {t} (h : ‖t‖ ≤ R * X) : log⁺ (house (b + S.int t)) ≤ 2 * C + log⁺ (house b) + log⁺ R := by
  grw [posLog_mono (house_nonneg _) (house_add_le ..), posLog_add, S.posLog_int_le h]
  linarith [S.one_le_const, log_le_sub_one_of_pos two_pos]

theorem deg_energy_le {m : ℕ} (z : m ≠ 0) (y : 0 ≤ Y) (h : 2 * m * Y ≤ R * X) :
    deg (S.energy (cube n Y) fun t => S.int (m • t)) ≤ 4 * C + 2 * log⁺ R + 6 * (2 * X / (Y + 1)) ^ n := by
  have x := S.pos
  grw [S.toFewResiduesSubgroup.deg_energy_le (H := C + log⁺ R) (fun _ => S.int_mem_members _) (cube_nonempty y) (fun h => (S.int_injective (S.injective h)).comp (nsmul_right_injective z)),
    S.deg_depth (by positivity), ← le_card_cube y]
  · simp only [div_pow, mul_pow]; exact le_of_eq (by field)
  intro i a j b
  rw [← map_sub, ← smul_sub]; apply S.posLog_int_le
  grw [norm_nsmul_le, norm_sub_le, (mem_cube y).1 a, (mem_cube y).1 b]; linarith

theorem deg_energy_le' {m : ℕ} (z : m ≠ 0) (y : X ≤ Y) (h : 2 * m * Y ≤ R * X) :
    deg (S.energy (cube n Y) fun t => S.int (m • t)) ≤ 4 * C + 2 * log⁺ R + 6 * 2 ^ n := by
  have x := S.pos
  have p := x.trans_le y
  grw [S.deg_energy_le z p.le h, (div_le_iff₀ (by positivity)).2 (show 2 * X ≤ 2 * (Y + 1) by linarith)]

theorem sum_rest_le (h : b ∈ S.members) (r : 1 ≤ R) :
    ∑ t ∈ cube n (R * X), deg |S.rest (b + S.int t)| ≤ 38 * (C + log⁺ (house b) + log R) * (100 * R * X) ^ n := by
  have x := S.one_le
  have c := S.one_le_const
  have y : X ≤ R * X := by nlinarith
  have p : 0 < R * X := by positivity
  set s := cube n (2 * (R * X))
  have l : log⁺ (4 * R) ≤ 4 + log R := by grw [posLog_mul, Scalar.posLog_le_self zero_le_four, posLog_of_one_le r]
  have a := S.expect_rest_le (s := s) S.int_mem_members (cube_nonempty (by positivity)) (S.int_injective <| S.injective ·) h fun i a j c => by
    rw [← map_sub]; apply S.posLog_add_le (R := 4 * R)
    grw [norm_sub_le, (mem_cube (by positivity)).1 a, (mem_cube (by positivity)).1 c]; linarith
  have e := S.deg_energy_le' (Y := 2 * (R * X)) (R := 4 * R) one_ne_zero (by linarith) (by simp; linarith)
  simp only [one_smul] at e
  have d : 2 * deg S.depth / #s ≤ 6 := div_le_of_le_mul₀ (by simp) (by simp) (by
    grw [S.deg_depth (by positivity), ← le_card_cube (by positivity), ← show X ≤ (2 * (R * X) + 1) / 2 by linarith]; linarith)
  have lb := posLog_nonneg (x := house b)
  have lr := log_nonneg r
  replace a : 𝔼 i ∈ s, 𝔼 j ∈ s, deg |S.rest (b + (S.int j - S.int i))| ≤ 38 * (C + log⁺ (house b) + log R) * 2 ^ n := by
    nlinarith [one_le_pow₀ (n := n) (one_le_two (α := ℝ))]
  have k : ∑ _ ∈ cube n (R * X), ∑ t ∈ cube n (R * X), deg |S.rest (b + S.int t)| ≤ ∑ i ∈ s, ∑ j ∈ s, deg |S.rest (b + (S.int j - S.int i))| := by
    have m {t u} (a : t ∈ cube n (R * X)) (b : u ∈ cube n (R * X)) : t + u ∈ s :=
      (mem_cube (by positivity)).2 (by grw [norm_add_le, (mem_cube p.le).1 a, (mem_cube p.le).1 b, two_mul])
    refine (sum_le_sum fun i a => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun t a => by simpa using m (u := 0) a (by simp [mem_cube, p.le]))
      fun _ _ _ => sum_nonneg fun _ _ => deg_abs_nonneg _)
    refine le_of_eq_of_le ?_ (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun t b => m b a) fun _ _ _ => deg_abs_nonneg _)
    rw [sum_image (add_left_injective i).injOn]; simp
  simp only [← card_mul_expect s, ← mul_expect] at k
  have z := sum_nonneg fun t (_ : t ∈ cube n (R * X)) => deg_abs_nonneg (S.rest (b + S.int t))
  grw [a, sum_const, nsmul_eq_mul, ← le_card_cube p.le, ← mul_assoc (#s : ℝ), ← sq, card_cube_le (Y := 2 * (R * X)) (by positivity),
    show 2 * (2 * (R * X)) + 1 ≤ 5 * (R * X) by linarith, ← (lt_add_one (R * X)).le] at k
  refine le_of_mul_le_mul_left (k.trans_eq ?_) (by positivity)
  rw [show 100 * R * X = 2 * 2 * 5 * 5 * (R * X) by ring]; simp only [mul_pow, div_pow]; field

def characterFrequency (a : Mode K) (i : Fin n) : ℝ := (a.2 * S.res a.1 (S.int (Pi.single i 1))).val / char a.1

theorem exponential_int (a : Mode K) (t) : S.modeCharacter a (S.int t) = 𝐞 (∑ i, S.characterFrequency a i * t i) := by
  have : a.2 * S.res a.1 (S.int t) = (∑ i, (a.2 * S.res a.1 (S.int (Pi.single i 1))).val * t i : ℤ) := by
    have := congrArg ((S.resHom a.1).comp (S.int.codRestrict _ S.int_mem_members)) (pi_eq_sum_univ' t)
    simp only [map_sum, map_zsmul] at this
    rw [show S.res a.1 (S.int t) = ∑ i, t i • S.res a.1 (S.int (Pi.single i 1)) from this]
    simp [mul_sum, mul_assoc, Int.cast_comm]
  rw [FewResiduesSubgroup.modeCharacter, this, ZMod.stdAddChar_coe, fourierChar_apply]
  simp only [characterFrequency, div_mul_eq_mul_div, ← sum_div]; push_cast; ring_nf

theorem deg_dual_card_le {m : ℕ} {ρ : ℝ} (z : m ≠ 0) (r : 1 ≤ ρ * X) (l : m ≤ R * (ρ * X)) (L : Mode K → Finset (Fin n → ℤ))
    (h : ∀ a, ∀ l ∈ L a, ∀ i, |l i - m * S.characterFrequency a i| ≤ ρ) : deg (S.dual fun a => #(L a)) ≤ 40 * (C + log⁺ R) * (16 * (n + 1) * (ρ * X)) ^ n := by
  have x := S.one_le
  have c := S.one_le_const
  have lr := posLog_nonneg (x := R)
  have p : 0 < ρ := by nlinarith
  set Y := 1 / (8 * (n + 1) * ρ) with e
  have y : 0 < Y := by positivity
  have : S.dual (fun a => #(L a)) ≤ (4 * (4 * ρ + 1) ^ n) • S.energy (cube n Y) fun t => S.int (m • t) := by
    rw [FewResiduesSubgroup.energy, ← map_smul]
    refine S.dual_mono fun a => ?_
    obtain k | ⟨l, k⟩ := (L a).eq_empty_or_nonempty
    · simp [k]; positivity
    have : 1 / 2 ≤ ‖𝔼 t ∈ cube n Y, S.modeCharacter a (S.int (m • t))‖ := by
      convert half_le_kernel y.le (by rw [e]; field_simp; simp) (h a l k) using 3 with t
      rw [exponential_int]; simp [mul_assoc, mul_left_comm]
    grw [card_near_le p.le (h a), Pi.smul_apply, smul_eq_mul, ← this]; linarith
  grw [deg_mono this, map_smul, smul_eq_mul, S.deg_energy_le (R := R) z y.le (by rw [e]; field_simp; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])]
  have a : (4 * ρ + 1) ^ n ≤ (16 * (n + 1) * (ρ * X)) ^ n := by gcongr 1; nlinarith [n.cast_nonneg (α := ℝ)]
  have b : (4 * ρ + 1) ^ n * (2 * X / (Y + 1)) ^ n ≤ (16 * (n + 1) * (ρ * X)) ^ n := by
    rw [← mul_pow]; gcongr 1; rw [e]; field_simp; nlinarith [n.cast_nonneg (α := ℝ)]
  nlinarith [show 0 ≤ (4 * ρ + 1) ^ n by positivity]

end SmallDir

end Grand
