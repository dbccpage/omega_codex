import Gln.GaussianModel.ArthurParameters.Arithmetic.Adeles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open NumberField Matrix GaussianFoundations.Ideles Module MeasureTheory
open scoped AdeleRing MatrixGroups Classical Pointwise
variable {E : Type} [Field E] [NumberField E] {r s : ℝ}

theorem mul_mem_cube {x y : 𝔸[E]} (p : x ∈ cube E r) (q : y ∈ cube E s) : x * y ∈ cube E (r * s) := by
  simpa using mul_mem_small (N := 1) (r := r) (by simpa) q

theorem mem_cube_of_arch {x : 𝔸[E]} (e : arch x = algebraMap ℝ _ r) (p : 0 ≤ r) (m : x ∈ integral E) : x ∈ cube E r :=
  ⟨by simp [e, Algebra.algebraMap_eq_smul_one, norm_le_iff_normAtPlace, mixedEmbedding.normAtPlace_smul, abs_of_nonneg p, -Prod.algebraMap_apply], m⟩

theorem nat_mem_cube (k : ℕ) : (k : 𝔸[E]) ∈ cube E k := mem_cube_of_arch (by simp) k.cast_nonneg (natCast_mem ..)

variable (E) in
def dilate (t : ℝ) : Idele E := realIdele E (-(finrank ℚ E * t))

@[simp] theorem dilate_zero : dilate E 0 = 1 := by simp [dilate]
theorem dilate_add (s t : ℝ) : dilate E (s + t) = dilate E s * dilate E t := by simp only [dilate, mul_add, neg_add, realIdele_add]
theorem dilate_neg (t : ℝ) : dilate E (-t) = (dilate E t)⁻¹ := by simp [dilate, realIdele_neg]
@[fun_prop] theorem continuous_dilate : Continuous (dilate E) := by unfold dilate; fun_prop

theorem dilate_mem (t : ℝ) : (dilate E t).1 ∈ cube E t.exp :=
  mem_cube_of_arch (by simp [dilate, (finrank_pos (R := ℚ) (M := E)).ne']) t.exp_nonneg fun v => by simp [dilate]

def height (x : Idele E) : ℝ := (inorm x).log / finrank ℚ E

@[simp] theorem height_mul (x y : Idele E) : height (x * y) = height x + height y := by
  simp [height, Real.log_mul (inorm_pos x).ne' (inorm_pos y).ne', add_div]
@[simp] theorem height_one : height (1 : Idele E) = 0 := by simp [height]
@[simp] theorem height_inv (x : Idele E) : height x⁻¹ = -height x := eq_neg_of_add_eq_zero_left (by rw [← height_mul]; simp)
@[simp] theorem height_diag (a : Eˣ) : height (GaussianFoundations.Ideles.diag a) = 0 := by simp [height]
@[simp] theorem height_dilate (t) : height (dilate E t) = t := by simp [height, dilate, (finrank_pos (R := ℚ) (M := E)).ne']

theorem inorm_height (x : Idele E) : inorm x = Real.exp (finrank ℚ E * height x) := by
  rw [height, mul_div_cancel₀ _ (by simpa using finrank_pos.ne'), Real.exp_log (inorm_pos x)]

theorem height_le {x : Idele E} (h : x.1 ∈ cube E r) : height x ≤ r.log := by
  rw [height, div_le_iff₀' (by simpa using finrank_pos), ← Real.log_pow]
  exact Real.log_le_log (inorm_pos x) (by simpa using inorm_le h ∅)

variable (E)

theorem dirichlet (p : 0 < r) : ∃ K : ℕ, 0 < K ∧ ∀ y : 𝔸[E], ∃ k ≤ K, 0 < k ∧ ∃ x, (k : 𝔸[E]) * y + algebraMap E _ x ∈ cube E r := by
  obtain ⟨R, -, h⟩ := exists_domain_subset E
  obtain ⟨T, -, c⟩ := (isCompact_cube (K := E) (r := R)).elim_nhds_subcover (fun z => (· - z) ⁻¹' cube E (r / 2)) fun z _ =>
    (continuous_sub_right z).tendsto' z 0 (sub_self z) (cube_mem_nhds (half_pos p))
  have (z : Adele E) : ∃ (a : E) (t : T), z + algebraMap E _ a - t ∈ cube E (r / 2) := by
    obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
    exact ⟨a, by simpa using c (h m)⟩
  choose a t m using this
  refine ⟨Fintype.card T + 1, by omega, fun y => ?_⟩
  obtain ⟨j, k, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card T + 1) => t (k.1 * y)) (by simp)
  wlog l : j < k generalizing j k
  · exact this k j ne.symm e.symm (by omega)
  refine ⟨k - j, by omega, by omega, a (k.1 * y) - a (j.1 * y), ?_⟩
  convert sub_mem_cube (m (k.1 * y)) (m (j.1 * y)) using 1
  · simp
  · rw [e, Nat.cast_sub l.le, map_sub]; ring

theorem minkowski (p : 0 < r) : ∃ M, ∀ x : Idele E, height x ≤ M → ∃ a : Eˣ, x * algebraMap E 𝔸[E] a ∈ cube E r := by
  have v := (Measure.measure_pos_of_mem_nhds volume (cube_mem_nhds (K := E) (half_pos p))).ne'
  obtain ⟨k, l⟩ := ENNReal.exists_nat_mul_gt v ENNReal.one_ne_top
  refine ⟨-k, fun x h => ?_⟩
  obtain ⟨a, _, ⟨y, my, rfl⟩, _, ⟨z, mz, rfl⟩, e⟩ := exists_algebraMap_mem ((isCompact_cube (K := E) (r := r / 2)).smul x⁻¹).measurableSet <| l.trans_le <| by
    have : (1 : ℝ) ≤ finrank ℚ E := mod_cast finrank_pos
    rw [volume_smul, ← ENNReal.ofReal_natCast, inorm_height, height_inv]
    gcongr
    exact le_trans (by nlinarith [k.cast_nonneg (α := ℝ)]) (Real.add_one_le_exp _)
  exact ⟨a, by simpa [← e, mul_sub, Units.smul_def] using sub_mem_cube my mz⟩

variable {E}

structure IsRound (κ : SL(2, 𝔸[E])) : Prop where
  small (i j) : κ i j ∈ cube E 1
  unitary : (κ.map arch).1ᴴ * κ.map arch = 1

theorem exists_rotation {𝕜 : Type} [RCLike 𝕜] (c d : 𝕜) : ∃ p q, star p * p + star q * q = 1 ∧ c * q = d * p ∧ ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 := by
  obtain rfl | ne := eq_or_ne c 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨r, pos, e⟩ : ∃ r > 0, r ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := ⟨_, by positivity, Real.sq_sqrt (by positivity)⟩
  refine ⟨c / r, d / r, ?_, by ring, ?_, ?_⟩
  · simp only [RCLike.star_def, RCLike.conj_mul]; norm_cast; simp [field, e]
  all_goals rw [norm_div, RCLike.norm_of_nonneg pos.le, div_le_one pos]; exact le_of_sq_le_sq (by simp [e]) pos.le

theorem rotation_unitary {R : Type} [CommRing R] [StarRing R] {p q : R} (one : star p * p + star q * q = 1) {X} (e : X = !![star q, -star p; p, q]) :
    Xᴴ * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, e] <;> first | ring1 | linear_combination one

theorem exists_round (c d : 𝔸[E]) : ∃ κ, IsRound κ ∧ c * κ 1 1 = d * κ 1 0 := by
  obtain ⟨p, q, one, e, lp, lq⟩ : ∃ p q, star p * p + star q * q = 1 ∧ arch c * q = arch d * p ∧ ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 := by
    choose p q one e lp lq using fun w => exists_rotation ((arch c).1 w) ((arch d).1 w)
    choose p' q' one' e' lp' lq' using fun w => exists_rotation ((arch c).2 w) ((arch d).2 w)
    exact ⟨(p, p'), (q, q'), Prod.ext (funext one) (funext one'), Prod.ext (funext e) (funext e'), by
      simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]; exact ⟨⟨lp, lp'⟩, lq, lq'⟩⟩
  have {K : Type} [NormedField K] (c d : K) : ∃ k : SL(2, K), c * k 1 1 = d * k 1 0 ∧ ∀ i j, ‖k i j‖ ≤ 1 := by
    obtain l | l := le_or_gt ‖c‖ ‖d‖
    · exact ⟨SL2.lower (c / d), by by_cases d = 0 <;> simp_all [field], by simp [div_le_one_of_le₀ l]⟩
    · exact ⟨⟨!![0, -1; 1, d / c], by simp⟩, by simp [mul_div_cancel₀ d (norm_pos_iff.1 ((norm_nonneg _).trans_lt l))], by simp [div_le_one_of_le₀ l.le]⟩
  choose k f l using fun v => this (ev v c) (ev v d)
  let κ := of fun i j => adele (!![star q, -star p; p, q] i j) (k · i j) (.of_forall fun v => mem_integers.2 (l v i j))
  have n (x : mixedEmbedding.mixedSpace E) : ‖star x‖ = ‖x‖ := by simp [Prod.norm_def]
  refine ⟨⟨κ, ?_⟩, ⟨fun i j => ⟨?_, (l · i j)⟩, ?_⟩, Adele.ext (by simpa [κ]) (by simpa [κ])⟩
  · rw [det_fin_two]; exact Adele.ext (by simpa [κ, add_comm]) (by simp [κ, SL2.det_eq])
  · fin_cases i <;> fin_cases j <;> simpa [κ, n]
  · exact rotation_unitary one (Matrix.ext fun i j => arch_adele ..)

theorem iwasawa_two (m : SL(2, 𝔸[E])) : ∃ d z κ, IsRound κ ∧ m = SL2.upper d * SL2.diag z * κ := by
  obtain ⟨κ, r, e⟩ := exists_round (m 1 0) (m 1 1)
  obtain ⟨b, rfl⟩ := mul_right_surjective κ m
  have o : b 1 0 = 0 := by simp only [SL2.mul_apply] at e; linear_combination e - b 1 0 * SL2.det_eq κ
  have d : b 0 0 * b 1 1 = 1 := by simpa [o] using SL2.det_eq b
  exact ⟨b 0 1 * b 0 0, ⟨_, _, d, (mul_comm ..).trans d⟩, κ, r, congrArg (· * κ) (by apply SL2.ext <;> simp [mul_assoc, o, d])⟩

variable (E) in
theorem exists_raise : ∃ M, ∀ (a : Idele E) (c : 𝔸[E]), height a ≤ M → ∃ (m : SL(2, E)) (d z κ : _), IsRound κ ∧
    SL2.twist a⁻¹ (m.map (algebraMap E _) * SL2.upper c) = SL2.upper d * SL2.diag z * κ ∧ 1 ≤ height z ∧ height a + height z ≤ 0 := by
  obtain ⟨K, pos, dir⟩ := dirichlet E (r := Real.exp (-1) / 2) (by positivity)
  obtain ⟨M, min⟩ := minkowski E (r := Real.exp (-1) / 2 / K) (by positivity)
  refine ⟨M, fun a c h => ?_⟩
  obtain ⟨ξ, p⟩ := min a h
  obtain ⟨k, l, o, x, q⟩ := dir (algebraMap E _ ξ * c)
  let y : Eˣ := .mk0 (k : E) (mod_cast o.ne') * ξ
  let m : SL(2, E) := ⟨!![0, -y⁻¹.1; y, x], by simp⟩
  obtain ⟨d, z, κ, r, e⟩ := iwasawa_two (SL2.twist a⁻¹ (m.map (algebraMap E _) * SL2.upper c))
  have e₀ : a.1 * ((k : 𝔸[E]) * algebraMap E 𝔸[E] ξ) = z⁻¹.1 * κ 1 0 := by simpa [m, y, mul_apply, vecMul, dotProduct] using congr($e 1 0)
  have e₁ : k * algebraMap E 𝔸[E] ξ * c + algebraMap E _ x = z⁻¹ * κ 1 1 := by
    simpa [m, y, mul_apply, vecMul, dotProduct, mul_mul_mul_comm a.1] using congr($e 1 1)
  refine ⟨m, d, z, κ, r, e, ?_, ?_⟩
  · suffices z⁻¹.1 ∈ cube E (Real.exp (-1)) by simpa using height_le this
    convert sub_mem_cube (mul_mem_cube q (r.small 0 0)) (mul_mem_cube (mul_mem_cube p (cube_mono (Nat.cast_le.2 l) (nat_mem_cube k))) (r.small 0 1)) using 1
    · congr 1; field
    · linear_combination κ 0 1 * e₀ - κ 0 0 * e₁ - z⁻¹.1 * SL2.det_eq κ
  · suffices (z * (a * GaussianFoundations.Ideles.diag y)).1 ∈ cube E 1 by simpa [add_comm] using height_le this
    simpa only [Units.val_mul, diag_val, y, Units.val_mk0, map_mul, map_natCast, e₀, Units.mul_inv_cancel_left] using r.small 1 0

end ArthurParameters.Arithmetic
