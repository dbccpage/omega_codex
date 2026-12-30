import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.PositiveBoxes
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionInvariants
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CellwiseApproximation

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real Filter Set ProbabilityTheory
open Cost.Marks (dim card_coord dim_pos DigitLevel value amount_apply Rounds Below modulus cast_modulus exists_rounds chi_ne restrict_prod restrict_prod')
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) {G : Gauss P.c.C}
  [Fact (G.sites ⊆ P.sitesᶜ)] {a n t k j : ℕ} {R η : ℝ}

def box (M : Model G (DigitLevel a n)) (t : ℕ) (ζ : ℂ) : L.SubspaceFlag := (√(dim a * t))⁻¹ • M.flag fun x => words (2 ^ t) (monom ζ⁻¹ * value x)

def standard (M : Model G (Vec a (2 ^ j))) (t : ℕ) (g : GaussianInt) : L.SubspaceFlag := (√(dim a * t))⁻¹ • M.flag fun e => words (2 ^ t) (monom g * frac e)

theorem dist_flag_le {Ω α β : Type} [Fintype Ω] (M : Model G Ω) {k : Ω → α} {k' : Ω → β} {U : ℝ} (p : 0 ≤ η) (h : 2 * gap k k' ≤ η ^ 2 * U) :
    dist ((√U)⁻¹ • M.flag k) ((√U)⁻¹ • M.flag k') ≤ η := by
  refine (Tests.dist_le_d2 (by simp) _ _).trans ?_
  rw [d2_smul (h := by positivity)]
  exact inv_mul_le_of_le_mul₀ (by positivity) p (by grw [M.d2_flag_le_gap, h, sqrt_mul (by positivity), sqrt_sq p, mul_comm])

def slack (a : ℕ) : ℝ := 4 * (carryEntropy a 0 + carryEntropy a 4) + carryEntropy a 8

theorem areBoxes (M : Model G (DigitLevel a n × Vec a (2 ^ j))) {ζ : Z → ℂ} (r : ∀ z ∈ T.zone R, Rounds a k n (T.χ z) (ζ z)) (ln : 3 * k + t + 10 ≤ n)
    (lj : 2 * k + t + 10 ≤ j) (pt : 0 < t) (p : η ∈ Icc 0 1) (l : slack a ≤ η ^ 2 * t) :
    AreBoxes T (standard (M.restrict .snd) t) R η fun z => box (M.restrict .fst) t (ζ z) := by
  let μ (ζ : ℂ) : Arr a := (2 : ℝ) ^ (-200 * n : ℤ) • monom ζ⁻¹
  have e (ζ : ℂ) (x : DigitLevel a n) : monom ζ⁻¹ * value x = μ ζ * x.arr := (mul_smul_comm _ _ x.arr).trans (smul_mul_assoc ..).symm
  have inv {z} (m : z ∈ T.zone R) : μ (T.χ z) * (2 : ℝ) ^ (200 * n : ℤ) • monom (T.χ z) = 1 := by
    rw [smul_mul_smul_comm, monom_inv_mul (chi_ne m.1), ← zpow_add₀ two_ne_zero]; simp
  have K : Below (400 * n) (modulus n : ℝ) := cast_modulus ▸ .zpow _
  have two : Below 1 (2 : ℝ) := ⟨by simp⟩
  have nm {e} {ω : Arr a} (h : Below e ω) : Below e ‖ω‖ := ⟨by simpa using h.le⟩
  have fit {z} (m : z ∈ T.zone R) : 2 * ‖((2 : ℝ) ^ (200 * n : ℤ) • monom (T.χ z) : Arr a)‖ + 1 ≤ modulus n := by
    rw [cast_modulus]; exact (((two.mul (nm ((Below.zpow (200 * n)).smul (r z m).left.up))).add (.zpow 0)).congr (by rw [zpow_zero])).le'
  have size {z} (m : z ∈ T.zone R) := (nm ((Below.zpow (-200 * n)).smul (r z m).left.down)).mul two
  have near {z} (m : z ∈ T.zone R) : Below (-300 * n + 1) (‖μ (ζ z) - μ (T.χ z)‖ * (2 * modulus n)) :=
    ((nm ((Below.zpow (-200 * n)).smul (r z m).symm.near)).mul (two.mul K)).congr (by rw [smul_sub])
  have d1 : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  have s0 := carryEntropy_nonneg a le_rfl; have s4 := carryEntropy_nonneg a zero_le_four; have s8 := carryEntropy_nonneg a (B := 8) (by norm_num)
  replace l : slack a ≤ η ^ 2 * (dim a * t) := l.trans (by gcongr; exact le_mul_of_one_le_left (by simp) d1)
  rw [slack] at l
  simp only [box, e]
  refine ⟨fun _ => Model.constW_flag _ _ _, fun z m => ?_, fun z m => ?_⟩
  · have lo := le_ent_words (N := 2 ^ t) (inv m) (fit m) (μ := μ (ζ z)) ((((size m).add (near m)).mono (f := -t - 1)).le'.trans_eq (by
      rw [zpow_sub₀ two_ne_zero]; simp))
    have hi := ent_words_le (N := 2 ^ t) fun x : DigitLevel a n => μ (ζ z) * x.arr
    rw [card_coord, Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two, mul_one] at lo hi
    refine ⟨_, Entropy.Rules.law_smul (Model.law_flag ..) (by positivity), ?_⟩
    have U : (0 : ℝ) < dim a * t := by positivity
    have : η ^ 2 * (dim a * t) ≤ η * (dim a * t) := by gcongr; nlinarith [p.1, p.2]
    rw [coe_toNNReal _ (mul_nonneg (sq_nonneg _) (ent_nonneg _)), inv_pow, sq_sqrt U.le, inv_mul_eq_div, div_sub_one U.ne', abs_div, abs_of_pos U, div_le_iff₀ U, abs_le]
    constructor <;> linarith
  · obtain ⟨γ, h⟩ := exists_gate_gap_le_carryEntropy (2 ^ t) (2 ^ j) (inv m) (fit m)
    refine ⟨M.gate γ, M.model_gate_mem_gate γ, fun y m' g eq => ?_⟩
    have eg : (monom g : Arr a) = monom (T.χ y)⁻¹ * monom (T.χ z) := by rw [← monom_mul, eq, inv_mul_cancel_left₀ (chi_ne m'.1)]
    have h := h _ (monom_mem g) (μ (ζ y)) (by
      rw [show monom g * μ (T.χ z) = μ (T.χ y) by rw [mul_smul_comm, eg, mul_assoc, monom_mul_inv (chi_ne m.1), mul_one], eg]
      exact le_of_le_of_eq ((((nm ((r y m').left.down.mul (r z m).left.up)).mul ((size m).add (two.mul (.zpow (-j))))).add (near m')).congr
        (f := -t) (by simp [μ])).le' (by simp))
    rw [standard, aut_smul, M.flag_restrict, M.flag_restrict, M.gate_smul_flag_eq_flag_comp_symm]
    refine dist_flag_le M p.1 ?_
    rw [← (uniform_equiv γ).gap_eq, gap_comm]; simp only [Equiv.symm_apply_apply, Lens.fst_get, Lens.snd_get]; linarith

theorem eventually_small (a : ℕ) : ∀ᶠ u : ℝ in atTop, ∀ {j t : ℕ} (M : Model G (Vec a (2 ^ j))), u ^ 4 ≤ t →
    ∀ g : GaussianInt, g ≠ 0 → log ‖(g : ℂ)‖ ≤ u → dist (standard M t g) (standard M t 1) ≤ u⁻¹ := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (6 * carryEntropy a 2 + 8 * dim a * a / log 2)] with u one big j t M l g ne le
  refine dist_flag_le M (by positivity) ?_
  have e : 1 ≤ exp u := one_le_exp (by linarith)
  have h := gap_small (N := 2 ^ t) (K₀ := 2 ^ j) ne (norm_monom_le (a := a) (le_exp_of_log_le le) e)
  have k := slip_mul_le_add_card_mul_logb (a := a) zero_le_two (one_le_pow₀ (n := 2 * a) e)
  rw [card_coord, logb_pow, logb, log_exp] at k
  simp only [map_one, monom_one, one_mul]
  calc _ ≤ (6 * carryEntropy a 2 + 8 * dim a * a / log 2) * u := by
        push_cast at k; rw [div_eq_mul_inv] at k ⊢; nlinarith [carryEntropy_nonneg a zero_le_two]
    _ ≤ u⁻¹ ^ 2 * u ^ 4 := by grw [big]; apply le_of_eq; field_simp
    _ ≤ _ := by gcongr; exact l.trans (le_mul_of_one_le_left (by simp) (mod_cast dim_pos a))

variable (G a) in
theorem exists_top : ∃ κ : ℕ, ∀ A : ℕ, ∀ ε > 0, ∃ c : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (ξ : ℝ) (R t k n : ℕ) (ζ : Z → ℂ), κ * log x ≤ ξ → 2 * ξ ≤ R →
    log x ≤ t → (R + t : ℝ) ≤ log x ^ A → 3 * k + t + 10 ≤ n → Fine R x ζ → (∀ z ∈ T.zone R, Rounds a k n (T.χ z) (ζ z)) →
      ∀ M : Model G (DigitLevel a n), ∃ (Y : T.B.BandFlag) (y : Z → L.SubspaceFlag), T.FunctionalBoundedBy c Y ∧ Y.LawSupportedIn (Icc (-c) c) ∧
        T.Imitates x R (fun z => box M t (ζ z)) Y ∧ CellIn P.IsSubspaceOfW y ∧ d2 Y (T.B.cells y) ≤ ε ∧
          ∀ z, T.B.ψ z ≠ 0 → Fits P (window ξ) 1 ε (y z) fun ω => box M t (ζ (z * (P.θ ω)⁻¹)) := by
  obtain ⟨κ, h⟩ := exists_top_box T
  obtain ⟨C, rounds⟩ := exists_rounds T a
  refine ⟨κ + 1, fun A ε p => (h (4 * (A + 1)) ε p).imp fun c h => ?_⟩
  have lim := (tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).comp tendsto_log_atTop
  filter_upwards [h, lim.eventually (eventually_small (G := G) a), lim.eventually_ge_atTop 1, lim.eventually_ge_atTop (slack a),
    tendsto_log_atTop.eventually_ge_atTop (1501 * C + 5500)] with x h small one sl big ξ R t k n ζ lξ lR lt lA ln fine r M
  have C0 := C.cast_nonneg (α := ℝ)
  have lp : 0 < log x := by linarith
  have four : (log x ^ (1 / 4 : ℝ)) ^ 4 = log x := by rw [← rpow_natCast, ← rpow_mul lp.le]; norm_num
  simp only [Function.comp] at small one sl
  generalize log x ^ (1 / 4 : ℝ) = u at *
  push_cast at lξ
  have pt : 0 < t := by exact_mod_cast lp.trans_le lt
  obtain ⟨ζ', fine', r'⟩ := rounds R (3 * (C * R) + t + 10) (by exact_mod_cast (by nlinarith [κ.cast_nonneg (α := ℝ)] : (0 : ℝ) < R))
  obtain ⟨M₁, rfl⟩ := M.exists_extend (Lens.fst (B := Vec a (2 ^ (2 * k + 2 * (C * R) + t + 10))))
  obtain ⟨M₂, e⟩ := (M₁.restrict .snd).exists_extend (Lens.snd (A := DigitLevel a (3 * (C * R) + t + 10)))
  have mem : u⁻¹ ∈ Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ one⟩
  have le : slack a ≤ u⁻¹ ^ 2 * t := by grw [← lt, ← four, sl]; field_simp; exact one
  have bound : (500 * (3 * (C * R) + t + 10) + C * R + R : ℕ) ≤ u ^ (4 * (A + 1)) := by
    grw [pow_mul, four, pow_succ, ← lA, ← big]; push_cast; nlinarith [R.cast_nonneg (α := ℝ)]
  exact h ξ R (standard (M₁.restrict .snd) t) _ (by linarith) lR ⟨fun _ => Model.constW_flag _ _ _, small _ (four ▸ lt),
    le_trans (Nat.cast_le.2 (by omega)) bound, _, (fine'.comp (box (M₂.restrict .fst) t)).mono le_rfl (le_trans (Nat.cast_le.2 (by omega)) bound),
    e ▸ areBoxes T M₂ (fun z m => r' _ le_rfl z m.1 m.2) le_rfl (by omega) pt mem le⟩ (fine.comp (box (M₁.restrict .fst) t))
    (areBoxes T M₁ r ln (by omega) pt mem le)

end FiniteCoverTheory.Generic.Marks
