import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.NormAndStripLaws
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.DispersionLiouville

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Real Filter Set
open Integers (placesOver)
variable {n : ℕ} {a x x' σ σ' ℓ ℓ' : ℝ} {d d' : Nat.Primes →₀ ℝ} {p : Nat.Primes}

theorem weights_mono (lo : x' ≤ x) (up : x + ℓ ≤ x' + ℓ') (p) : Marks.weights ℓ x p ≤ Marks.weights ℓ' x' p := by
  rw [Marks.weights_apply]
  split_ifs with h
  exacts [by rw [Marks.weights_apply, ite_eq_left ⟨lo.trans h.1, h.2.trans_le up⟩], Marks.weights_nonneg ..]

theorem mem_of_weights (h : (a • Marks.weights ℓ x) p ≠ 0) : x ≤ log p ∧ log p < x + ℓ :=
  (ite_ne_right_iff.1 (Marks.weights_apply ▸ right_ne_zero_of_mul h)).1

structure Far (n : ℕ) (a : ℝ) : Prop where
  big : (10 : ℝ) ≤ n
  one : 1 ≤ a
  near {ℓ x : ℝ} : 0 ≤ ℓ → a ≤ x → n * |(Marks.weights ℓ x).degree - ℓ| ≤ 1

structure Fills (d : Nat.Primes →₀ ℝ) (x σ : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ d p
  le : ∀ p, d p ≤ exp σ * Marks.weights 3 x p
  big : exp σ ≤ 20 * d.degree

theorem Fills.depths (h : Fills d x σ) : Depths d := ⟨h.nonneg, by linarith [h.big, exp_pos σ]⟩

namespace Far
variable (h : Far n a) (l : a ≤ x)
include h l

theorem degree_mem (p : 0 ≤ ℓ := by norm_num) : (Marks.weights ℓ x).degree ∈ Icc (ℓ - 1 / 10) (ℓ + 1 / 10) := by
  have := abs_le.1 (show |(Marks.weights ℓ x).degree - ℓ| ≤ 1 / 10 by nlinarith [h.near p l, h.big, abs_nonneg ((Marks.weights ℓ x).degree - ℓ)])
  constructor <;> linarith

theorem depths (p : 1 ≤ ℓ := by norm_num) : Depths (Marks.weights ℓ x) :=
  ⟨Marks.weights_nonneg _ _, by linarith [(h.degree_mem (ℓ := ℓ) l (by linarith)).1]⟩

theorem fills (lo : x ≤ x') (up : x' ≤ x + 2) (le : σ ≤ σ') (ge : σ' ≤ σ + 1) : Fills (exp σ • Marks.weights 1 x') x σ' where
  nonneg := ((h.depths (l.trans lo)).smul (exp_pos σ)).nonneg
  le p := mul_le_mul (exp_le_exp.2 le) (weights_mono lo (by linarith) p) (Marks.weights_nonneg ..) (exp_pos _).le
  big := by
    grw [ge, exp_add, Marks.degree_smul]
    nlinarith [(h.degree_mem (ℓ := 1) (l.trans lo)).1, exp_pos σ, exp_one_lt_d9]

theorem degree_le (t : Fills d x σ) : d.degree ≤ 4 * exp σ := by
  have := Marks.degree_nonneg (u := exp σ • Marks.weights 3 x - d) fun p => sub_nonneg.2 (t.le p)
  rw [map_sub, Marks.degree_smul] at this
  nlinarith [(h.degree_mem (ℓ := 3) l).2, exp_pos σ]

end Far

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {c c' : (ZMod (2 ^ n))ˣ → L.SubspaceFlag} {ξ₀ F δ : ℝ}

variable (D) in
structure Frame (a ξ₀ F δ : ℝ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : Prop extends Orbit c, Obeys D ξ₀ F c where
  far : Far n a
  low : a ≤ ξ₀
  wide : 4 * n ≤ exp F
  one_le : 1 ≤ δ
  near (p : Nat.Primes) : ξ₀ ≤ log p → log p ≤ ξ₀ + 5 → d2 (c (oddUnit n p)) (c 1) ≤ δ

variable (D) in
abbrev spread (d : Nat.Primes →₀ ℝ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : L.SubspaceFlag := blend D d fun p => c (oddUnit n p)

namespace Frame
variable [Motives.Averages L] (h : Frame D a ξ₀ F δ c)
include h

theorem d2_plain (l : a ≤ x) (t u) :
    d2 (spread D (exp (x - t) • Marks.weights 1 x) fun v => c (u * v)) (plain D 1 t x fun v => c (u * v)) ≤ 1 := by
  have k := h.far.depths (ℓ := 1) l
  have b := (k.smul (exp_pos (x - t))).norm_le D fun p => h.norm_eq (u * oddUnit n p)
  rw [plain, k.average_eq D (exp_pos _) fun p => c (u * oddUnit n p), d2_comm]
  conv_lhs => arg 2; rw [← Flag.one_smul (spread ..)]
  rw [d2_smul_smul _ k.pos.le zero_le_one, mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [h.sq_norm_le, h.far.big]) (abs_nonneg _)).trans (h.far.near zero_le_one l)

theorem norm_plain (l : a ≤ x) (t) : |‖plain D 4 t x c‖ ^ 2 - 16 * ‖spread D (exp (x - t) • Marks.weights 4 x) c‖ ^ 2| ≤ 9 := by
  have k := h.far.depths (ℓ := 4) l
  have b := ((k.smul (exp_pos (x - t))).sq_norm_le D fun p => h.norm_eq (oddUnit n p)).trans h.sq_norm_le
  have m := h.far.degree_mem (ℓ := 4) l
  rw [plain, k.average_eq D (exp_pos _) fun p => c (oddUnit n p), Flag.norm_smul _ k.pos.le,
    show ∀ r s : ℝ, (r * s) ^ 2 - 16 * s ^ 2 = s ^ 2 * (r - 4) * (r + 4) from fun _ _ => by ring, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  grw [b, h.far.near (by norm_num) l, one_mul]
  exact abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩

theorem exists_centre (l : ξ₀ + 1 ≤ x) (σ) :
    ∃ y, ∀ d, Fills d x σ → d2 y (spread D d c) ^ 2 + (‖c 1‖ ^ 2 - ‖spread D d c‖ ^ 2) ≤ (30 * δ) ^ 2 := by
  obtain ⟨b, k⟩ := h.norm
  obtain ⟨x₀, ⟨lo₀, up₀⟩, e₀⟩ := k 0 ξ₀ le_rfl
  obtain ⟨x₁, ⟨lo, up⟩, e₁⟩ := k (x - 1 - σ) (x - 1) (by linarith)
  have l₀ := h.low.trans lo₀
  have l₁ : a ≤ x₁ := by linarith [h.low]
  have low := ((h.far.depths (ℓ := 4) l₀).smul (exp_pos (x₀ - 0))).dispersion_le D (h.neutral 1) (fun p => h.norm_eq (oddUnit n p))
    fun p m => h.near p (lo₀.trans (mem_of_weights m).1) (by linarith [(mem_of_weights m).2])
  refine ⟨_, fun d t => (((h.far.depths (ℓ := 4) l₁).smul (exp_pos (x₁ - (x - 1 - σ)))).lower D (r := 300) t.depths
    (fun p => h.norm_eq (oddUnit n p)) (fun p => (t.le p).trans ?_) ?_).trans ?_⟩
  · exact mul_le_mul (exp_le_exp.2 (by linarith)) (weights_mono (by linarith) (by linarith) p) (Marks.weights_nonneg ..) (exp_pos _).le
  · have : exp (x₁ - (x - 1 - σ)) ≤ exp σ * 3 := by
      grw [show x₁ - (x - 1 - σ) ≤ σ + 1 by linarith, exp_add, show exp 1 ≤ 3 by linarith [exp_one_lt_d9]]
    grw [Marks.degree_smul, (h.far.degree_mem (ℓ := 4) l₁).2, this]
    linarith [t.big, exp_pos σ]
  · linarith [abs_le.1 e₀, abs_le.1 e₁, abs_le.1 (h.norm_plain l₀ 0), abs_le.1 (h.norm_plain l₁ (x - 1 - σ)), one_le_pow₀ (n := 2) h.one_le]

theorem norm_sq_sub_spread_le (l : ξ₀ + 1 ≤ x) (t : Fills d x σ) : ‖c 1‖ ^ 2 - ‖spread D d c‖ ^ 2 ≤ (30 * δ) ^ 2 :=
  (h.exists_centre l σ).elim fun _ k => (le_add_of_nonneg_left (sq_nonneg _)).trans (k d t)

theorem d2_le {f : ℝ} (l : ξ₀ + 1 ≤ x) (t : Fills d x σ) (t' : Fills d' x σ') (hf : |σ' - σ| ≤ f) :
    d2 (spread D d c) (spread D d' c) ≤ 60 * δ * (f + 2) := by
  have δ0 := one_pos.trans_le h.one_le
  have step {d d' σ} (t : Fills d x σ) (t' : Fills d' x σ) : d2 (spread D d c) (spread D d' c) ≤ 60 * δ := by
    obtain ⟨y, k⟩ := h.exists_centre l σ
    have k {d} (t : Fills d x σ) : d2 y (spread D d c) ≤ 30 * δ :=
      le_of_sq_le_sq (by linarith [k d t, t.depths.sq_norm_le D fun p => h.norm_eq (oddUnit n p)]) (by positivity)
    linarith [d2_triangle (spread D d c) y (spread D d' c), d2_comm y (spread D d c), k t, k t']
  wlog le : σ ≤ σ' generalizing σ σ' d d'
  · exact (d2_comm ..).trans_le (this t' t ((abs_sub_comm ..).trans_le hf) (le_of_not_ge le))
  have all (j : ℕ) : ∀ d' σ', Fills d' x σ' → σ ≤ σ' → σ' ≤ σ + j → d2 (spread D d c) (spread D d' c) ≤ 60 * δ * (j + 1) := by
    induction j with
    | zero => intro d' σ' t' p q; simpa using step t (le_antisymm p (by simpa using q) ▸ t')
    | succ j ih =>
      intro d' σ' t' p q
      push_cast at q ⊢
      have k := @Far.fills _ _ x x (max (σ' - 1) σ) (h := h.far) (l := by linarith [h.low]) (lo := le_rfl) (up := by linarith)
      exact (d2_triangle ..).trans ((add_le_add (ih _ _ (k _ le_rfl (by linarith)) (le_max_right ..) (max_le (by linarith) (by simp)))
        (step (k _ (max_le (by linarith) p) (by linarith [le_max_left (σ' - 1) σ])) t')).trans (by linarith))
  exact (all ⌈f⌉₊ d' σ' t' le (by linarith [Nat.le_ceil f, le_of_abs_le hf])).trans
    (mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one ((abs_nonneg _).trans hf)]) (by positivity))

theorem nested (h' : Frame D a ξ₀ F δ c') (l : ξ₀ + 1 ≤ x) (gap : a ≤ x' - x - 1) (t : Fills d x σ) (t' : Fills d' x' σ')
    (same : |σ' - x' - (σ - x)| ≤ F) : ∃ (e : Nat.Primes →₀ ℝ) (f : Nat.Primes → Nat.Primes →₀ ℝ), Depths e ∧
      (∀ p, e p ≠ 0 → p.1 ≠ 2 ∧ log p ≤ x' - x ∧ Depths (f p)) ∧
      d2 (spread D d' c') (blend D e fun p => spread D (f p) fun u => c' (oddUnit n p * u)) ≤ 500 * δ * F ∧
      d2 (spread D d c) (blend D e fun p => spread D (f p) c) ≤ 500 * δ * F := by
  have a1 := h.far.one
  have low := h.low
  have F1 : 1 ≤ F := exp_le_exp.1 (by linarith [h.wide, h.far.big, exp_one_lt_d9])
  have δ1 := h.one_le
  have δF : δ ≤ δ * F := by nlinarith
  obtain ⟨s₁, s₂⟩ := abs_le.1 same
  have E := (h.far.depths (ℓ := 1) gap).smul (exp_pos (σ' + 2 * F))
  set e := exp (σ' + 2 * F) • Marks.weights 1 (x' - x - 1)
  have odd {p} (m : e p ≠ 0) : p.1 ≠ 2 := fun q => by
    have := (mem_of_weights m).1; rw [q] at this; push_cast at this; linarith [log_two_lt_d9]
  have height {c d x σ} (h : Frame D a ξ₀ F δ (n := n) c) (t : Fills d x σ) (l : a ≤ x) (le : σ ≤ σ' + F) :
      (spread D d c).height ≤ .ofReal (e.degree / 2) := by
    refine (t.depths.height_le D fun p => h.norm_eq _).trans (ENNReal.ofReal_le_ofReal ?_)
    grw [h.far.degree_le l t, le, h.sq_norm_le, Marks.degree_smul, ← (h.far.degree_mem (ℓ := 1) gap).1, two_mul F, ← add_assoc, exp_add (σ' + F),
      ← h.wide]
    linarith [show 0 ≤ exp (σ' + F) * n by positivity]
  choose! y mem close using fun p (m : e p ≠ 0) => h'.cross (x' - σ' - 3 * F) (x' - log p) (by linarith [(mem_of_weights m).2]) p (odd m)
  have lower {p} (m : e p ≠ 0) : Fills (exp (y p - (x' - σ' - 3 * F)) • Marks.weights 1 (y p)) x _ :=
    h.far.fills (by linarith) (by linarith [(mem p m).1, (mem_of_weights m).2]) (by linarith [(mem p m).2, (mem_of_weights m).1]) le_rfl (by linarith)
  refine ⟨e, _, E, fun p m => ⟨odd m, by linarith [(mem_of_weights m).2], (lower m).depths⟩,
    (E.liouville D (e := 400 * δ * F) (height h' t' (by linarith) (by linarith)) fun p m => ?_).trans (by linarith),
    (E.liouville D (e := 480 * δ * F) (height h t (by linarith) (by linarith)) fun p m => ?_).trans (by linarith)⟩
  all_goals obtain ⟨p₁, p₂⟩ := mem_of_weights m; obtain ⟨y₁, y₂⟩ := mem p m
  · have depth : e p = exp (x' - log p - (x' - σ' - 3 * F) - F) * log p := by
      rw [Finsupp.smul_apply, Marks.weights_apply, ite_eq_left ⟨p₁, p₂⟩, show x' - log p - (x' - σ' - 3 * F) - F = σ' + 2 * F - log p by ring,
        exp_sub, exp_log (Integers.prime_pos p), smul_eq_mul]
      ring
    have d₁ := h'.d2_plain (x := y p) (by linarith) (x' - σ' - 3 * F) (oddUnit n p)
    have d₂ := (d2_comm ..).trans_le (h'.d2_plain (x := y p + log p) (by linarith) (x' - σ' - 3 * F) 1)
    have d₃ := h'.d2_le (f := 3 * F + 1) (by linarith) (h.far.fills (x' := y p + log p) (σ := y p + log p - (x' - σ' - 3 * F)) (by linarith)
      (by linarith) (by linarith) le_rfl (by linarith)) t' (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [one_mul] at d₂
    have d₄ := (d2_triangle ..).trans (add_le_add d₂ d₃)
    rw [depth]
    refine (integral_mono (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) fun v => (rampDist_triangle ..).trans <|
      add_le_add ((rampDist_le_l2Dist ..).trans d₁) ((rampDist_triangle ..).trans (add_le_add le_rfl ((rampDist_le_l2Dist ..).trans d₄)))).trans ?_
    rw [integral_add (integrable_const _) (BddReal.integrable (by fun_prop)), integral_add (BddReal.integrable (by fun_prop)) (integrable_const _)]
    simp only [integral_const, probReal_univ, _root_.one_smul]
    linarith [close p m]
  · have := h.d2_le (f := 4 * F + 2) l (lower m) t (abs_le.2 ⟨by linarith, by linarith⟩)
    refine (integral_mono (BddReal.integrable (by fun_prop)) (integrable_const _) fun v => (rampDist_le_l2Dist ..).trans this).trans ?_
    simp only [integral_const, probReal_univ, _root_.one_smul]
    linarith

end FiniteCoverTheory.DivisibilityMarkings.Fan.Frame
