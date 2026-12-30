import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.ThinVectors
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open Entropy Real

variable {Ω I κ : Type} {a n t k : ℕ} {e : ℤ} {ω : Arr a} {ζ ζ' χ χ' : ℂ}

def box (t : ℕ) (ζ : ℂ) (x : DigitLevel a n) (c : Coord a) : ZMod (2 ^ t) := word t (coord (monom ζ⁻¹ * value x) c)

theorem close_of_box {x y : DigitLevel a n} (h : box t ζ x = box t ζ y) (c) : Close (1 - t) (coord (monom ζ⁻¹ * (value x - value y)) c) :=
  (close_of_word (congrFun h c)).congr (by rw [mul_sub, map_sub]; rfl)

theorem close_of_lattice {l} (m : l ∈ lattice a) (h : Below e (ω - l)) (c) : Close e (coord ω c) := by
  obtain ⟨j, rfl⟩ := mem_lattice.1 m
  exact ⟨j c, by simpa using h.coord c⟩

theorem Below.shrink {x y : ℝ} (b : Below e (x - y)) {s : ℕ} (h : word (s + 2) (2 ^ (-e - 1) * x) = word (s + 2) (2 ^ (-e - 1) * y)) :
    Below (e - s) (x - y) :=
  ((Below.zpow (e + 1)).mul ((close_of_word h).below (((Below.zpow (-e - 1)).mul b).congr (mul_sub ..).symm))).congr
    (by rw [← mul_sub, ← mul_assoc, ← two_add]; simp)

variable [Fintype Ω] {K : Ω → κ}

theorem given_box_le {X : Ω → DigitLevel a n} (h : ∀ x y, K x = K y → box t ζ (X x) = box t ζ (X y)) (r : Rounds a k n χ ζ) (r' : Rounds a k n χ' ζ')
    {p : ℕ} {ϖ : GaussianInt} (pos : 0 < p) (b : Below k ((p : ℝ) ^ (2 * a))) (q : p * χ = χ' * ϖ) (w : t ≤ n) (l : k < n) :
    given (fun x => box t ζ' (X x)) K ≤ dim a * (4 * k + 9) := by
  refine (given_pi fun c => given_word_le (fun x => coord (monom ζ'⁻¹ * value (X x)) c) (fun x => box (k + 2) ζ' (X x) c) (ent_word_le _) (3 * k + 4)
    fun x y e carry => ?_).trans_eq (by rw [card_coord]; push_cast; ring)
  have m := smul_monom_mem (a := a) (p := p) (ζ := χ'⁻¹ * χ) («π» := ϖ) (by rw [mul_left_comm, q, inv_mul_cancel_left₀ r'.1.ne])
  rw [monom_mul] at m
  have size := b.smul (r'.1.down.mul r.1.up)
  have v := (below_value (X x)).sub (below_value (X y))
  choose j near using close_of_box (h x y e)
  have near := below_of_coord (e := 1 - t) (ω := monom ζ⁻¹ * (value (X x) - value (X y)) - ofInt j) (by simpa using near)
  obtain ⟨i, small⟩ := close_of_word carry
  rw [← Pi.sub_apply (coord _), ← map_sub, ← mul_sub] at small ⊢
  generalize value (X x) - value (X y) = Δ at *
  have key := close_of_lattice (e := 3 * k + 3 - t) (ω := (p : ℝ) ^ (2 * a) • (monom ζ'⁻¹ * Δ)) (mul_mem m (ofInt_mem j))
    (((size.mul near).add (((size.mul r.near).sub (b.smul r'.near)).mul v)).congr (by
      simp only [Algebra.smul_def]
      linear_combination (-(algebraMap ℝ (Arr a) ((p : ℝ) ^ (2 * a))) * monom χ'⁻¹ * Δ) * monom_mul_inv (a := a) r.1.ne)) c
  obtain ⟨u, key⟩ := key
  have key := Close.below (e := 3 * k + 3 - t) ⟨u - p ^ (2 * a) * i, key.congr (by simp; ring)⟩ (b.mul small).mono
  have inv : Below 0 ((p : ℝ) ^ (2 * a))⁻¹ := .of_le (by positivity) (by simpa using Nat.cast_inv_le_one (α := ℝ) (p ^ (2 * a)))
  exact ⟨i, (inv.mul key).congr (by field_simp)⟩

abbrev Frac (a t : ℕ) := Cube fun _ : Coord a => t

def frac (n : ℕ) (f : Frac a t) : Move a := 2 ^ (200 * n - t) • f.move

theorem coord_frac (w : t ≤ 200 * n) (f : Frac a t) (c) : coord (amount n (frac n f)) c = f.move c / 2 ^ t := by
  rw [frac, amount_pow, amount_apply, smul_smul, ← zpow_natCast, ← two_add, show ((200 * n - t : ℕ) + -200 * n : ℤ) = -t by omega]
  simp [div_eq_inv_mul]

theorem below_frac (w : t ≤ 200 * n) (f : Frac a t) : Below 1 (amount n (frac n f)) :=
  below_of_coord (e := 0) fun c => ((f.below c).mul (.zpow (-t))).congr (by simp [coord_frac w, div_eq_mul_inv])

def loss (a k : ℕ) : ℝ := dim a * (dim a * (k + 11) + (k + 6))

theorem given_frac_le {X : Ω → DigitLevel a n} {f : Ω → Frac a t} (tame : Tame a k ζ) {n₀ : ℕ} (w : t ≤ 200 * n₀) (up : n₀ < n)
    (h : ∀ x y, K x = K y → box t ζ (X x) = box t ζ (X y) ∧ X x + Vec.of (lift n n₀ (frac n₀ (f x))) = X y + Vec.of (lift n n₀ (frac n₀ (f y)))) :
    given f K ≤ loss a k := by
  let carry (x c) := (word (3 + 2) (2 ^ (-(400 * n + 1 : ℤ) - 1) * (X x c).val),
    word (k + 3 + 2) (2 ^ (-(k + 2 : ℤ) - 1) * coord (monom ζ⁻¹ * value (X x)) c))
  have few : ent carry ≤ Fintype.card (Coord a) * (k + 11) := ent_pi' fun c => by grw [ent_pair_le, ent_word_le, ent_word_le]; push_cast; linarith
  refine (given_pi (b := Fintype.card (Coord a) * (k + 11) + ((k + 3 : ℕ) + 3)) fun c => ?_).trans_eq (by rw [card_coord, loss]; push_cast; ring)
  convert given_word_le (t := t) (k := K) (fun x => coord (amount n₀ (frac n₀ (f x))) c) carry few (k + 3) fun x y e same => ?_ with x
  · rw [coord_frac w, word_div]; simp [Cube.move]
  obtain ⟨b, e⟩ := h x y e
  have size := (below_frac w (f y)).sub (below_frac w (f x))
  have eq : value (X x) - value (X y) = amount n₀ (frac n₀ (f y)) - amount n₀ (frac n₀ (f x)) := by
    rw [← amount_lift up.le, ← amount_lift up.le, ← map_sub] at size ⊢
    generalize lift n n₀ (frac n₀ (f x)) = m at *; generalize lift n n₀ (frac n₀ (f y)) = m' at *
    rw [value, value, ← map_sub]; congr 1; ext c
    obtain ⟨j, q⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((X y c).val + m' c) ((X x c).val + m c) (modulus n)).1 (by simpa using congrFun e.symm c)
    have s₁ := (((below_val cast_modulus (X x c)).sub (below_val cast_modulus (X y c))).mono (f := 400 * n + 1)).shrink (congrArg (· c |>.1) same)
    have s₂ := ((Below.zpow (200 * n)).smul size).coord c
    rw [← ofInt_eq, coord_ofInt] at s₂
    have : Below (-1) (j : ℝ) := ((Below.zpow (-(400 * n))).mul (s₁.sub s₂)).congr (by
      rw [zpow_neg, eq_inv_mul_iff_mul_eq₀ (by positivity), ← cast_modulus, Pi.sub_apply]
      have := congrArg (Int.cast : ℤ → ℝ) q
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at this ⊢; linarith)
    obtain rfl : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this.abs.trans_lt (by norm_num : _ < (1 : ℝ)))
    simp only [Pi.sub_apply]; omega
  have near := below_of_coord fun c => (close_of_box b c).below (by
    have := ((tame.down.mul (eq ▸ size)).coord c).mono (f := k + 2)
    rw [mul_sub, map_sub] at this ⊢
    exact (this.shrink (congrArg (· c |>.2) same)).mono)
  exact (((tame.up.mul near).coord c).neg.congr (by rw [← mul_assoc, monom_mul_inv tame.ne, eq]; simp)).close

variable [Nonempty Ω] [Fintype I] [DecidableEq I] {l : Lens Ω (I → DigitLevel a n)}

theorem logb_words : logb 2 (Nat.card (I → ZMod (2 ^ t))) = Fintype.card I * t := by simp [logb_pow]

theorem logb_frac : logb 2 (Fintype.card (Ω × (I → Frac a t))) = logb 2 (Nat.card Ω) + Fintype.card I * (dim a * t) := by
  rw [Fintype.card_prod, Nat.cast_mul, logb_mul (by positivity) (by positivity), ← card_coord]; simp [logb_pow]

theorem ent_box_le (X : Ω → I → Coord a → ZMod (2 ^ t)) : ent X ≤ Fintype.card I * (dim a * t) :=
  ent_pi' fun _ => card_coord (a := a) ▸ ent_pi' fun _ => ent_word_le _

theorem word_origin (w : t ≤ 200 * n) (ζ : ℂ) (x : DigitLevel a n) (r : ℝ) (j : ZMod (2 ^ t)) :
    word t (form ζ (value (x + Vec.of (Pi.single origin (2 ^ (200 * n - t) * j.val)))) + r) = word t (form ζ (value x) + r) + j := by
  obtain ⟨i, e⟩ := form_origin ζ x (2 ^ (200 * n - t) * j.val)
  rw [e, add_right_comm, word_add_int, add_right_comm]
  convert word_add (t := t) (form ζ (value x) + r) j.val using 3
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_two, ← mul_assoc, ← zpow_natCast, ← two_add, show (-200 * n + (200 * n - t : ℕ) : ℤ) = -t by omega]
    simp [div_eq_inv_mul]
  · simp

theorem ent_goal (w : t ≤ 200 * n) (ζ : ℂ) {r : Ω → I → ℝ} (low : ∀ v x, r (l.set v x) = r x) :
    ent (fun x i => word t (form ζ (value (l.get x i)) + r x i)) = Fintype.card I * t :=
  (given_eq_of_gates (k' := fun _ => ()) fun u v =>
    ⟨l.perm (Equiv.addRight fun i => Vec.of (Pi.single origin (2 ^ (200 * n - t) * (v i - u i).val))), fun x => ⟨rfl, fun e => funext fun i => by
      simp only [Lens.perm_apply, Lens.get_set, low, Equiv.coe_addRight, Pi.add_apply]
      rw [word_origin w, ← e, add_sub_cancel]⟩⟩).2.1.trans logb_words

section
variable {n₀ : ℕ} (tame : Tame a k ζ) (w : t ≤ 200 * n₀) (up : n₀ < n) {γ : (I → Frac a t) → Equiv.Perm Ω}
  (top : ∀ f x i, l.get (γ f x) i = l.get x i + Vec.of (lift n n₀ (frac n₀ (f i))))
include tame w up top

theorem given_id_le {K : Ω × (I → Frac a t) → κ} (h : ∀ x y, K x = K y → ∀ i, box t ζ (l.get x.1 i) = box t ζ (l.get y.1 i)) :
    given id (fun x => (K x, γ x.2 x.1)) ≤ Fintype.card I * loss a k := by
  refine (given_mono (k' := Prod.snd) (fun x y e f => Prod.ext ?_ f) fun _ _ => id).trans
    (given_pi fun i => given_frac_le (X := (l.get ·.1 i)) tame w up fun x y e => ?_) <;> rw [Prod.mk.injEq] at e
  · simpa [f] using e.2
  · exact ⟨h x y e.1 i, by rw [← top, ← top, e.2]⟩

theorem le_ent_box : Fintype.card I * (dim a * t - loss a k) ≤ ent fun x i => box t ζ (l.get x i) := by
  have := given_id_le tame w up top (K := fun x i => box t ζ (l.get x.1 i)) fun _ _ => congrFun
  rw [given_id, logb_frac] at this
  rw [← (uniform_fst (Ω' := I → Frac a t)).ent_eq]
  linarith [ent_pair_le (k := fun (x : Ω × (I → Frac a t)) i => box t ζ (l.get x.1 i)) (k' := fun x => γ x.2 x.1), ent_le_card fun x : _ × _ => γ x.2 x.1]

theorem modular_link {r : Ω → I → ℝ} (low : ∀ v x, r (l.set v x) = r x)
    (keeps : ∀ f i, Rare (-t - 1) fun x => form ζ (value (l.get (γ f x) i)) + r (γ f x) i ≠ form ζ (value (l.get x i)) + r x i) :
    Modular (fun x : Ω × (I → Frac a t) => (fun i => word t (r x.1 i), fun i => box t ζ (l.get x.1 i))) (fun x => γ x.2 x.1)
      (fun x i => word t (form ζ (value (l.get x.1 i)) + r x.1 i)) id (Fintype.card I * loss a k) := by
  have big : dim a + 5 ≤ loss a k := by
    have : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
    have : 0 ≤ (dim a * (dim a * (k + 11) + k) : ℝ) := by positivity
    unfold loss; linarith
  have pos : 0 ≤ Fintype.card I * loss a k := by unfold loss; positivity
  refine ⟨given_pi fun i => (given_word_le' _ (dim a + 2) fun x y e => ?_).trans (by push_cast; linarith), given_pi fun i => ?_,
    given_id_le tame w up top fun x y e => congrFun (congrArg Prod.snd e), (given_eq_zero.2 fun _ _ e => congrArg _ e).trans_le pos, ?_⟩
  · rw [Prod.mk.injEq] at e
    refine ((Close.sum card_idx_le fun j => close_of_box (congrFun e.2 i) (j, false)).add (close_of_word (congrFun e.1 i))).congr ?_
    rw [← sigma_apply, ← form_apply, map_sub]; ring
  · have := rare_prod (e := -t - 1) (Q := fun _ => False) (R := fun x : Ω × (I → Frac a t) => word t (form ζ (value (l.get x.1 i)) + r x.1 i) ≠
      word t (form ζ (value (l.get (γ x.2 x.1) i)) + r (γ x.2 x.1) i)) (by simp [Rare]) fun f _ => (keeps f i).imp (fun _ h e => h (by rw [e])) le_rfl
    refine (given_mono (fun _ _ _ => id) fun x y e => by rw [e]).trans ((condEntropy_le_of_prob_ne (this.mono (f := -t)).le').trans ?_)
    have u : √(2 ^ (-t : ℤ)) ≤ 1 := sqrt_le_one.2 (by simpa using two_le_two (e := -t) (f := 0))
    have v : 2 ^ (-t : ℤ) * logb 2 (Nat.card (ZMod (2 ^ t))) ≤ 1 := by simpa [logb_pow, inv_mul_le_one₀] using le_two_pow t
    linarith [(dim a).cast_nonneg (α := ℝ)]
  · have goal := ent_goal (Ω := Ω × (I → Frac a t)) (l := .trans .fst l) (t := t) (by omega) ζ (r := (r ·.1)) fun _ _ => low ..
    grw [ent_pair_le, ent_box_le, ent_pi' fun _ => ent_word_le _, ent_le_card fun x : _ × _ => γ x.2 x.1, ent_id, logb_frac]
    simp only [Lens.trans_get, Lens.fst_get] at goal
    linarith

end

def splice (t : ℕ) (x y : ℝ) : ℝ := (y + ⌊2 ^ t * x - y⌋) / 2 ^ t

theorem splice_add (x y d : ℝ) : splice t (x + d) (y + 2 ^ t * d) = splice t x y + d := by
  rw [splice, splice, show 2 ^ t * (x + d) - (y + 2 ^ t * d) = 2 ^ t * x - y by ring]; field_simp; ring

theorem gap_splice (X : Ω → I × Bool → ℝ) :
    gap (fun x j => word t (X x j)) (fun x i => word (2 * t) (splice t (X x (i, false)) (X x (i, true)))) ≤ Fintype.card I * 26 := by
  let S (x i) := splice t (X x (i, false)) (X x (i, true))
  have near (x i) : Below (-t) (X x (i, false) - S x i) := ((Below.zpow (-t)).mul (.floor (2 ^ t * X x (i, false) - X x (i, true)))).congr
    (by simp only [S, splice, zpow_neg, zpow_natCast]; field_simp; ring)
  have int (x i) : Close (-t) (2 ^ t * S x i - X x (i, true)) := (Close.int (e := -t) ⌊2 ^ t * X x (i, false) - X x (i, true)⌋).congr
    (by simp only [S, splice]; field_simp; ring)
  refine (add_le_add (given_pi fun j => given_word_le' _ 3 fun x y e => ?_) (given_pi fun i =>
    (given_le_add_given _ _ fun x => word (t + 2) (S x i)).trans (add_le_add (given_word_le' _ 3 fun x y e => ?_)
      (given_word_le' _ 5 fun x y e => ?_)))).trans ?_
  · obtain ⟨i, b⟩ := j
    have c : Close _ (S x i - S y i) := close_of_word (congrFun e i)
    cases b
    exacts [(c.add ((near x i).sub (near y i)).close).congr (by ring), ((c.pow t).sub ((int x i).sub (int y i))).congr (by ring)]
  · rw [Prod.mk.injEq] at e
    obtain ⟨j, b⟩ := close_of_word e.1
    have c := (((close_of_word (congrFun e.2 (i, true))).add ((int x i).sub (int y i))).sub (.int (e := -t) (2 ^ t * j))).congr
      (y := 2 ^ t * (S x i - S y i - j)) (f := 3 - t) (by push_cast; ring)
    exact ⟨j, ((Below.zpow (-t)).mul (c.below ((Below.pow t).mul b).mono)).congr (by simp [S])⟩
  · exact ((close_of_word (congrFun e (i, false))).sub ((near x i).sub (near y i)).close).congr (by ring)
  · simp only [Fintype.card_prod, Fintype.card_bool]; push_cast; linarith

end FiniteCoverTheory.Cost.Marks
