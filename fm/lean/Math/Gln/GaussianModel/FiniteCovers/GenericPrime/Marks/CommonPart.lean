import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.PositiveBoxes
import Gln.GaussianModel.FiniteCovers.GenericPrime.Probability.MeanOfCopies
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.ThinVectors

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag Entropy Cost Real
open Cost.Marks (dim card_coord DigitLevel value amount Move lift amount_lift form ofInt_eq Tame Rounds Below modulus cast_modulus below_value below_amount)
variable {Ω : Type} [Fintype Ω] {a n n₀ N t t' k j q : ℕ} {b δ : ℝ} {χ ζ : ℂ}

theorem gap_word (a) (p : 0 < N) {x x' : Ω → ℝ} (h : ent (fun s => word N (x s - x' s)) ≤ b) :
    gap (fun s => word N (x s)) (fun s => word N (x' s)) ≤ 2 * (b + carryEntropy a 2) :=
  (add_le_add
    ((near_word a ((Near.refl _).and (near_ent _ h)) N x zero_le_two fun _ _ e =>
      ((close_of_word p e.1).add (close_of_word p e.2)).congr (by ring) (le_of_eq (by ring))).given_le fun _ _ h => h.2)
    ((near_word a ((Near.refl _).and (near_ent _ h)) N x' zero_le_two fun _ _ e =>
      ((close_of_word p e.1).add (close_of_word p e.2).neg).congr (by ring) (le_of_eq (by ring))).given_le fun _ _ h => h.2)).trans (by linarith)

theorem Tight.ent_word {X : Ω → Arr a} (h : Tight b 0 X) (Q : ℕ) {x : Ω → ℝ} (c : ∀ s, Close (N : ℝ)⁻¹ (x s - Q * sigma (X s))) :
    ent (fun s => word N (x s)) ≤ b + carryEntropy a 2 :=
  (given_const _ ()).symm.trans_le ((near_word a (h.near _) N x zero_le_two fun s s' e =>
    (((c s).add (c s').neg).add (e.sigma.mul Q)).congr (by rw [map_sub]; ring) (le_of_eq (by ring))).given_le fun _ _ h => h.2)

theorem ent_word_of_close (a) {x : Ω → ℝ} (c : ∀ s, Close (N : ℝ)⁻¹ (x s)) : ent (fun s => word N (x s)) ≤ carryEntropy a 2 := by
  simpa using (Tight.of_close (a := a) (X := fun _ : Ω => 0) fun _ => .of_mem (zero_mem _)).ent_word 0 (x := x) (N := N) (by simpa)

theorem norm_le_unit {E : Type} [SeminormedAddCommGroup E] {x : E} {e} (h : Below e x) (t : ℕ) (l : e ≤ -t := by omega) : ‖x‖ ≤ ((2 ^ t : ℕ) : ℝ)⁻¹ := by
  simpa using (h.mono l).le

theorem mul_amount (μ : Arr a) (m : Move a) : μ * amount n m = (2 : ℝ) ^ (-200 * n : ℤ) • μ * ofInt m :=
  (mul_smul_comm _ _ (ofInt m)).trans (smul_mul_assoc ..).symm

theorem tight_value (μ : Arr a) (x : Ω → DigitLevel a n) {m : Ω → Move a} (h : ∀ s, Below (100 * n) (amount n (m s))) :
    Tight (carryEntropy a 0) 0 fun s => μ * (value (x s + Vec.of (m s)) - value (x s) - amount n (m s)) :=
  (tight_overflow ((2 : ℝ) ^ (-200 * n : ℤ) • μ) x (v := m) fun s c => by
    have := ((((Below.zpow (200 * n)).smul (h s)).congr (f := 400 * n) (ofInt_eq n (m s))).coord c).abs
    rw [coord_ofInt, ← cast_modulus] at this; exact_mod_cast this).congr
    (fun s => by simp only [mul_sub]; exact congrArg₂ _ (congrArg₂ _ (mul_amount ..) (mul_amount ..)) (mul_amount ..)) le_rfl le_rfl

def total (χ : ℂ) (x : DigitLevel a n₀) (x' : DigitLevel a n) : ℝ := form χ (value x) + form χ (value x')

theorem ent_total (up : n₀ ≤ n) (χ) (x : Ω → DigitLevel a n₀) (x' : Ω → DigitLevel a n) {m : Ω → Move a} (h : ∀ s, Below (100 * n₀) (amount n₀ (m s))) (Q N : ℕ) :
    ent (fun s => word N (Q * total χ (x s + Vec.of (-m s)) (x' s + Vec.of (lift n n₀ (m s))) - Q * total χ (x s) (x' s))) ≤
      carryEntropy a 0 + carryEntropy a 0 + carryEntropy a 2 :=
  (((tight_value (monom χ⁻¹) x (m := fun s => -m s) fun s => by simpa using (h s).neg).add
    (tight_value (monom χ⁻¹) x' (m := fun s => lift n n₀ (m s)) fun s => (h s).congr (amount_lift up _))).congr (fun _ => rfl) le_rfl (by simp)).ent_word Q
    fun s => (Close.int 0).congr (by
      simp only [total, Cost.Marks.form_apply, amount_lift up, map_neg (amount n₀), mul_sub, mul_neg, map_add sigma, map_sub sigma, map_neg sigma]
      push_cast; ring) (by positivity)

abbrev Spare (a n₀ : ℕ) := Vec a (2 ^ (201 * n₀))

def Spare.move (e : Spare a n₀) : Move a := fun c => (e c).val

theorem Spare.below (e : Spare a n₀) : Below (n₀ + 1) (amount n₀ e.move) :=
  (below_amount (n := n₀) (e := (201 * n₀ : ℕ)) (Cost.Marks.Cube.below (K := fun _ => 201 * n₀) e)).mono

def both (t : ℕ) (χ g : ℂ) (x : DigitLevel a n₀) (x' : DigitLevel a n) := (word (2 ^ t) (form χ (value x)), words (2 ^ t) (monom g * (monom χ⁻¹ * value x')))

theorem gap_both {ζ' g : ℂ} (r : Rounds a k n₀ χ ζ) (r' : Rounds a j n (χ / g) ζ') (l : k + t + 1 ≤ 300 * n₀) (l' : t + 1 ≤ 300 * n)
    (x : Ω → DigitLevel a n₀) (x' : Ω → DigitLevel a n) :
    gap (fun s => (word (2 ^ t) (form ζ (value (x s))), words (2 ^ t) (monom ζ'⁻¹ * value (x' s)))) (fun s => both t χ g (x s) (x' s)) ≤
      4 * carryEntropy a 2 + 2 * carryEntropy a 4 :=
  (gap_pair_le ..).trans ((add_le_add (gap_word a (by positivity) (ent_word_of_close a fun s => .of_abs (norm_le_unit (r.symm.form (below_value (x s))) t)))
    (Tight.gap_le (.of_close fun s => (IsCloseArray.of_norm (norm_le_unit (r'.symm.near.mul (below_value (x' s))) t)).congr
      (by rw [inv_div, div_eq_mul_inv, monom_mul]; ring) le_rfl) (by positivity) le_rfl)).trans (by linarith))

def linkLoss (a : ℕ) (K : ℝ) : ℝ := 4 * (carryEntropy a 0 + carryEntropy a 0 + carryEntropy a 2) + 5 * carryEntropy a (K * (8 * (a + 1) ^ 2))

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {K : ℝ}

theorem d2_common (M : Model G (Ω × ((Fin j → Bool) → Spare a n₀))) (tame : Tame a k χ) (up : n₀ ≤ n) (lk : k + 2 ≤ n₀) (lt : t' ≤ n₀)
    {g : GaussianInt} (norm : g.norm = q) (p : 0 < q) (size : Below (100 * n₀) ((q : ℝ) ^ a)) (one : 1 ≤ K) (l : 2 ^ t * (q : ℝ) ^ a ≤ K * 2 ^ t')
    (l' : 2 ^ t' ≤ K * (2 ^ t * (q : ℝ) ^ a)) (x : Ω → DigitLevel a n₀) (x' : Ω → DigitLevel a n) :
    d2 (midTree fun i => M.flag fun s => both t' χ g (x s.1 + Vec.of (-(s.2 i).move)) (x' s.1 + Vec.of (lift n n₀ (s.2 i).move)))
      (M.flag fun s => word (2 ^ t) ((q : ℝ) ^ a * total χ (x s.1) (x' s.1))) ≤ √(2 * linkLoss a K) + √((dim a + 1) * t' / 2 ^ j) := by
  let m : Arr a := (2 : ℝ) ^ (-200 * n₀ : ℤ) • monom χ⁻¹
  have two : Below 1 (2 : ℝ) := ⟨by simp⟩
  have nm {e} {ω : Arr a} (h : Below e ω) : Below e ‖ω‖ := ⟨by simpa using h.le⟩
  obtain ⟨v, shift⟩ := exists_tight_shift (K := 2 ^ (201 * n₀)) (m := m) (m' := (2 : ℝ) ^ (200 * n₀ : ℤ) • monom χ)
    (by rw [smul_mul_smul_comm, monom_inv_mul tame.ne, ← zpow_add₀ two_ne_zero]; simp)
    ((((two.mul (nm ((Below.zpow (200 * n₀)).smul tame.up))).add (.zpow 0)).congr (f := (201 * n₀ : ℕ)) (by rw [zpow_zero])).le'.trans_eq
      (by rw [zpow_natCast]; simp))
  let R (s : Ω) := monom χ⁻¹ * value (x' s) - corner a (⌊(q : ℝ) ^ a * total χ (x s) (x' s)⌋ / (q : ℝ) ^ a)
  have mean := dilute_flag M (.ofEquiv (.prodCongrRight fun s => .addRight fun _ => v (R s)))
    (fun s => word (2 ^ t) ((q : ℝ) ^ a * total χ (x s) (x' s))) fun e => (word (2 ^ t') (sigma (m * e.arr)), words (2 ^ t') (monom g * (m * e.arr)))
  refine (d2_triangle ..).trans (add_le_add (d2_midTree_le fun i => (M.d2_flag_le_gap ..).trans ?_) (mean.trans ?_))
  · have keeps := ent_total up χ (fun s : Ω × (_ → Spare a n₀) => x s.1) (x' ·.1) (m := fun s => (s.2 i).move) (fun s => (s.2 i).below.mono) 1 (2 ^ t')
    simp only [Nat.cast_one, one_mul] at keeps
    have := gap_link (N' := 2 ^ t) (δ := ‖m‖ * 2) norm p (by positivity) (by positivity) one (mod_cast l) (mod_cast l')
      ((le_abs_self _).trans (norm_le_unit (size.mul ((nm ((Below.zpow (-200 * n₀)).smul tame.down)).mul two)) t')) keeps
      (X := fun s => monom χ⁻¹ * value (x' s.1 + Vec.of (lift n n₀ (s.2 i).move))) (V := fun s => m * Vec.arr (s.2 i + v (R s.1)))
      (((tight_value (monom χ⁻¹) (x' ·.1) (m := fun s => lift n n₀ (s.2 i).move) fun s => (s.2 i).below.congr (amount_lift up _)).add
        (shift (·.2 i) (R ·.1)).neg).congr (fun s => by
          have : monom χ⁻¹ * amount n (lift n n₀ (s.2 i).move) = m * (s.2 i).arr := by rw [amount_lift up]; exact mul_amount ..
          simp only [R]; linear_combination this) (le_add_of_nonneg_right (carryEntropy_nonneg a zero_le_two)) (zero_add _).le)
    simp only [total, ← Cost.Marks.form_apply, add_sub_cancel_right] at this
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left this zero_le_two)
  · gcongr
    refine (ent_pair_le ..).trans ((add_le_add (ent_le_card _) (ent_words_le _)).trans_eq ?_)
    rw [card_coord, Nat.card_zmod, Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two]; ring

end FiniteCoverTheory.Generic.Marks
