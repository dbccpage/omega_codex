import Gln.GaussianModel.FiniteCovers.CostFunction.Arrays
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Carries
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Preliminaries.Carries

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open Entropy Cost Real
open scoped ComplexConjugate
variable {Ω α : Type} [Fintype Ω] {a N N' K : ℕ} {δ δ' x y b B R : ℝ} {ω ω' : Arr a}

def word (N : ℕ) (x : ℝ) : ZMod N := ⌊N * x⌋

def words (N : ℕ) (ω : Arr a) (c : Coord a) : ZMod N := word N (coord ω c)

def Close (δ x : ℝ) : Prop := ∃ m : ℤ, |x - m| ≤ δ

def IsCloseArray (δ : ℝ) (ω : Arr a) : Prop := ∃ l ∈ lattice a, ‖ω - l‖ ≤ δ

namespace Close
theorem int (m : ℤ) : Close 0 m := ⟨m, by simp⟩
theorem of_abs (h : |x| ≤ δ) : Close δ x := ⟨0, by simpa⟩
theorem congr (h : Close δ x) (e : y = x) (l : δ ≤ δ') : Close δ' y := e ▸ h.imp fun _ h => h.trans l
theorem neg : Close δ x → Close δ (-x) := fun ⟨m, h⟩ => ⟨-m, by push_cast; rwa [← neg_sub', abs_neg]⟩
theorem add : Close δ x → Close δ' y → Close (δ + δ') (x + y) := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, by push_cast; grind⟩
theorem mul (n : ℕ) : Close δ x → Close (n * δ) (n * x) := fun ⟨m, h⟩ => ⟨n * m, by
  push_cast; rw [← mul_sub, abs_mul, Nat.abs_cast]; gcongr⟩
end Close

namespace IsCloseArray
theorem of_mem (h : ω ∈ lattice a) : IsCloseArray 0 ω := ⟨ω, h, by simp⟩
theorem of_norm (h : ‖ω‖ ≤ δ) : IsCloseArray δ ω := ⟨0, zero_mem _, by simpa⟩
theorem congr (h : IsCloseArray δ ω) (e : ω' = ω) (l : δ ≤ δ') : IsCloseArray δ' ω' := e ▸ h.imp fun _ h => ⟨h.1, h.2.trans l⟩
theorem neg : IsCloseArray δ ω → IsCloseArray δ (-ω) := fun ⟨l, m, h⟩ => ⟨-l, neg_mem m, by rwa [← neg_sub', norm_neg]⟩
theorem add : IsCloseArray δ ω → IsCloseArray δ' ω' → IsCloseArray (δ + δ') (ω + ω') := fun ⟨l, m, h⟩ ⟨l', n, k⟩ =>
  ⟨l + l', add_mem m n, by rw [add_sub_add_comm]; exact norm_add_le_of_le h k⟩
theorem mul (g : ω' ∈ lattice a) (n : ‖ω'‖ ≤ R) : IsCloseArray δ ω → IsCloseArray (R * δ) (ω' * ω) := fun ⟨l, m, h⟩ =>
  ⟨ω' * l, mul_mem g m, by rw [← mul_sub]; exact norm_mul_le_of_le n h⟩
theorem coord (h : IsCloseArray δ ω) (c) : Close δ (coord ω c) := by
  obtain ⟨l, mem, h⟩ := h
  obtain ⟨m, rfl⟩ := mem_lattice.1 mem
  exact ⟨m c, by simpa using (abs_coord_le _ c).trans h⟩
theorem sigma (h : IsCloseArray δ ω) : Close ((a + 1) ^ 2 * δ) (sigma ω) := by
  obtain ⟨l, mem, h⟩ := h
  obtain ⟨m, rfl⟩ := mem_lattice.1 mem
  refine ⟨∑ k, m (k, false), le_of_eq_of_le ?_ ((abs_sigma_le (ω - ofInt m)).trans (by gcongr))⟩
  rw [map_sub, sigma_apply (ofInt m)]; simp only [coord_ofInt, Int.cast_sum]
end IsCloseArray

theorem word_fract (N : ℕ) (x : ℝ) : word N x = ⌊N * Int.fract x⌋ := by
  rw [word, Int.fract, mul_sub, show (N : ℝ) * ⌊x⌋ = (N * ⌊x⌋ : ℤ) by simp, Int.floor_sub_intCast]; simp

theorem abs_fract_sub_le (p : 0 < N) (h : word N x = word N y) : |Int.fract x - Int.fract y| ≤ (N : ℝ)⁻¹ := by
  have n : (0 : ℝ) < N := by positivity
  have m (x : ℝ) : ⌊N * Int.fract x⌋ % N = ⌊N * Int.fract x⌋ := Int.emod_eq_of_lt (by positivity)
    (Int.floor_lt.2 (by simpa using mul_lt_of_lt_one_right n (Int.fract_lt_one x)))
  rw [word_fract, word_fract, ZMod.intCast_eq_intCast_iff', m, m] at h
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos n] at this
  rw [← one_div, le_div_iff₀' n]; exact this.le

theorem close_of_word (p : 0 < N) (h : word N x = word N y) : Close (N : ℝ)⁻¹ (x - y) :=
  ⟨⌊x⌋ - ⌊y⌋, le_of_eq_of_le (by unfold Int.fract; push_cast; ring_nf) (abs_fract_sub_le p h)⟩

theorem close_of_words (p : 0 < N) (h : words N ω = words N ω') : IsCloseArray (2 * (N : ℝ)⁻¹) (ω - ω') := by
  choose m l using fun c => close_of_word p (congrFun h c)
  exact ⟨_, ofInt_mem m, norm_le_of_coord fun c => by simpa using l c⟩

theorem given_word_le (p : 0 ≤ B) {c : Ω → α} {X : Ω → ℝ} (h : ∀ s s', c s = c s' → Close (B / N) (X s - X s')) :
    given (fun s => word N (X s)) c ≤ logb 2 (2 * B + 3) := by
  refine given_le_of_choices (by linarith) fun s => ?_
  obtain ⟨S, l, m⟩ := Isolation.Basics.exists_ball (ε := B + 1) (N * X s) (by linarith)
  refine ⟨S.image Int.cast, by linarith [(Nat.cast_le (α := ℝ)).2 (S.card_image_le (f := (Int.cast : _ → ZMod N)))], fun s' e => ?_⟩
  obtain ⟨j, k⟩ := h _ _ e
  refine Finset.mem_image.2 ⟨⌊N * X s'⌋ - N * j, m _ ?_, by simp [word]⟩
  have : |N * (X s' - X s - j)| ≤ B := by
    rw [abs_mul, Nat.abs_cast, mul_comm]; exact mul_le_of_le_div₀ p (by simp) k
  push_cast; rw [abs_le] at this ⊢
  constructor <;> linarith [Int.floor_le (N * X s'), Int.lt_floor_add_one (N * X s')]

def carryEntropy (a : ℕ) (B : ℝ) : ℝ := Fintype.card (Coord a) * logb 2 (2 * B + 3)

theorem logb_two_mul_add_three_le_slip (a) (p : 0 ≤ B) : logb 2 (2 * B + 3) ≤ carryEntropy a B :=
  le_mul_of_one_le_left (logb_nonneg one_lt_two (by linarith)) (Nat.one_le_cast.2 Fintype.card_pos)

theorem carryEntropy_nonneg (a) (p : 0 ≤ B) : 0 ≤ carryEntropy a B := (logb_nonneg one_lt_two (by linarith)).trans (logb_two_mul_add_three_le_slip a p)

theorem slip_mul_le_add_card_mul_logb (p : 0 ≤ B) (o : 1 ≤ R) : carryEntropy a (R * B) ≤ carryEntropy a B + Fintype.card (Coord a) * logb 2 R := by
  rw [carryEntropy, carryEntropy, ← mul_add, ← logb_mul (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two (by positivity) (by linarith)) (by positivity)

variable {k : Ω → α} {r : Ω → Ω → Prop}

theorem near_ent {β : Type} (k : Ω → α) {c : Ω → β} (h : ent c ≤ b) : Near k b fun s s' => c s = c s' :=
  .of_given ((given_le_ent ..).trans h)

theorem near_word (a) (h : Near k b r) (N) (X : Ω → ℝ) (p : 0 ≤ B) (l : ∀ s s', r s s' → Close (B / (N : ℕ)) (X s - X s')) :
    Near k (b + carryEntropy a B) fun s s' => r s s' ∧ word N (X s) = word N (X s') := by
  obtain ⟨_, c, g, e⟩ := h
  refine ⟨_, fun s => (word N (X s), c s), ?_, fun s s' h => ⟨e _ _ (congrArg Prod.snd h), congrArg Prod.fst h⟩⟩
  rw [given_pair]
  linarith [logb_two_mul_add_three_le_slip a p, given_word_le p (c := fun s => (c s, k s)) fun s s' h => l _ _ (e s s' (congrArg Prod.fst h))]

theorem near_words (h : Near k b r) (N) (X : Ω → Arr a) (p : 0 ≤ B) (l : ∀ s s', r s s' → IsCloseArray (B / (N : ℕ)) (X s - X s')) :
    Near k (b + carryEntropy a B) fun s s' => r s s' ∧ words N (X s) = words N (X s') := by
  obtain ⟨_, c, g, e⟩ := h
  refine ⟨_, fun s => (words N (X s), c s), ?_, fun s s' h => ⟨e _ _ (congrArg Prod.snd h), congrArg Prod.fst h⟩⟩
  rw [given_pair, add_comm]
  exact add_le_add g (given_pi_le_mul fun i => given_word_le p fun s s' h => by simpa using (l _ _ (e s s' (congrArg Prod.fst h))).coord i)

def Tight (b δ : ℝ) (X : Ω → Arr a) : Prop := ∃ c : Ω → Arr a, ent c ≤ b ∧ ∀ s, IsCloseArray δ (X s - c s)

namespace Tight
variable {X Y V : Ω → Arr a} {b' : ℝ}

theorem of_close (h : ∀ s, IsCloseArray δ (X s)) : Tight 0 δ X := ⟨fun _ => 0, by simp, by simpa⟩

theorem congr (h : Tight b δ X) (e : ∀ s, Y s = X s) (l : b ≤ b') (k : δ ≤ δ') : Tight b' δ' Y :=
  h.imp fun _ h => ⟨h.1.trans l, fun s => (h.2 s).congr (by rw [e]) k⟩

theorem add : Tight b δ X → Tight b' δ' Y → Tight (b + b') (δ + δ') fun s => X s + Y s := fun ⟨c, e, h⟩ ⟨c', e', k⟩ =>
  ⟨fun s => c s + c' s, (ent_mono (k' := fun s => (c s, c' s)) fun _ _ h => by grind).trans ((ent_pair_le ..).trans (add_le_add e e')),
    fun s => ((h s).add (k s)).congr (by ring) le_rfl⟩

theorem mul (g : ω ∈ lattice a) (n : ‖ω‖ ≤ R) : Tight b δ X → Tight b (R * δ) fun s => ω * X s := fun ⟨c, e, h⟩ =>
  ⟨fun s => ω * c s, (ent_mono (k' := c) fun _ _ h => by grind).trans e, fun s => ((h s).mul g n).congr (by ring) le_rfl⟩

theorem neg : Tight b δ X → Tight b δ fun s => -X s := fun ⟨c, e, h⟩ =>
  ⟨fun s => -c s, (ent_mono (k' := c) fun _ _ h => by grind).trans e, fun s => (h s).neg.congr (by ring) le_rfl⟩

theorem near (k : Ω → α) : Tight b δ X → Near k b fun s s' => IsCloseArray (2 * δ) (X s - X s') := fun ⟨c, e, h⟩ =>
  (near_ent k e).impl fun s s' e => ((h s).add (h s').neg).congr (by rw [e]; ring) (two_mul δ).ge

theorem gap_le (h : Tight b δ fun s => X s - V s) (p : 0 < N) (l : δ ≤ (N : ℝ)⁻¹) :
    gap (fun s => words N (X s)) (fun s => words N (V s)) ≤ 2 * (b + carryEntropy a 4) := by
  have key {X V : Ω → Arr a} (h : Tight b δ fun s => X s - V s) : given (fun s => words N (X s)) (fun s => words N (V s)) ≤ 0 + b + carryEntropy a 4 :=
    (near_words ((Near.refl _).and (h.near _)) N X (by norm_num) fun s s' e =>
      ((close_of_words p e.1).add e.2).congr (by ring) (by rw [div_eq_mul_inv]; linarith)).given_le fun _ _ h => h.2
  rw [gap]; linarith [key h, key (X := V) (V := X) (h.neg.congr (by simp) le_rfl le_rfl)]

end Tight

theorem tight_overflow [NeZero K] (m : Arr a) (x : Ω → Vec a K) {v : Ω → Coord a → ℤ} (h : ∀ s c, |v s c| ≤ K) :
    Tight (carryEntropy a 0) 0 fun s => m * (Vec.arr (x s + .of (v s)) - (x s).arr - ofInt (v s)) := by
  have p : (0 : ℤ) < K := by simpa using NeZero.pos K
  refine ⟨_, (ent_mono (k' := fun s c => (((x s c).val : ℤ) + v s c) / K) fun s s' e => ?_).trans ((ent_pi_le _).trans ?_),
    fun s => .of_norm (by rw [sub_self, norm_zero])⟩
  · have key (s) : Vec.arr (x s + .of (v s)) - (x s).arr - ofInt (v s) = ofInt fun c => -(K * ((((x s c).val : ℤ) + v s c) / K)) := by
      rw [Vec.arr, Vec.arr, ← map_sub, ← map_sub]; congr 1; ext c
      have := ZMod.val_intCast (n := K) ((x s c).val + v s c)
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.emod_def] at this
      simp only [Pi.sub_apply, Pi.add_apply, Vec.of_apply]; linarith
    simp only [key, show ∀ c, (((x s c).val : ℤ) + v s c) / K = _ from congrFun e]
  · refine (Finset.sum_le_sum fun c _ => ent_le_of_abs_le zero_le_one fun s => ?_).trans (by norm_num [carryEntropy])
    have := abs_le.1 (h s c); have := (x s c).val_lt
    exact_mod_cast abs_le.2 ⟨Int.le_ediv_of_mul_le p (by omega), Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul p (by omega))⟩

theorem exists_shift {m m' : Arr a} (e : m * m' = 1) (ω : Arr a) :
    ∃ v : Coord a → ℤ, (∀ c, |(v c : ℝ)| ≤ 2 * ‖m'‖ + 1) ∧ IsCloseArray (‖m‖ * 2) (m * ofInt v - ω) := by
  refine ⟨intPart (m' * (ω - ofInt (intPart ω))), fun c => ?_, -ofInt (intPart ω), neg_mem (ofInt_mem _),
    le_of_eq_of_le ?_ (norm_mul_le_of_le le_rfl (norm_sub_intPart (m' * (ω - ofInt (intPart ω)))))⟩
  · have := abs_le.1 ((abs_coord_le _ c).trans (norm_mul_le_of_le (le_refl ‖m'‖) (norm_sub_intPart ω)))
    rw [intPart]; generalize coord (m' * (ω - ofInt (intPart ω))) c = x at *
    exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  · rw [← norm_neg]; congr 1; linear_combination (ofInt (intPart ω) - ω) * e

theorem exists_tight_shift [NeZero K] {m m' : Arr a} (e : m * m' = 1) (l : 2 * ‖m'‖ + 1 ≤ K) :
    ∃ v : Arr a → Vec a K, ∀ {Ω : Type} [Fintype Ω] (x : Ω → Vec a K) (X : Ω → Arr a),
      Tight (carryEntropy a 0) (‖m‖ * 2) fun s => m * Vec.arr (x s + v (X s)) - m * (x s).arr - X s := by
  choose v small h using exists_shift e
  exact ⟨fun ω => .of (v ω), fun x X => ((tight_overflow m x (v := fun s => v (X s)) fun s c => by exact_mod_cast (small _ c).trans l).add
    (.of_close fun s => h (X s))).congr (fun s => by ring) (by simp) (by simp)⟩

end FiniteCoverTheory.Generic.Marks
