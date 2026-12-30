import Gln.GaussianModel.FiniteCovers.IsolatedValues.Preliminaries.Carries
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace FiniteCoverTheory.Isolation
open Basics Entropy Matrix Real Set

def ReadingData.bits (k : ReadingData) : ℝ := k.cap / log 2

variable {D n : ℕ} {k : ReadingData} {c v : Fin D → ℝ} {η ε g : ℝ} {Ω W : Type*} [Fintype Ω]

theorem ReadingData.bits_eq (k : ReadingData) : k.bits = logb 2 (Nat.card (k.ι → ZMod k.B)) := by
  rw [Nat.card_fun]; simp [bits, cap, logb]

theorem Basics.cap_nonneg (k : ReadingData) : 0 ≤ k.cap := by unfold ReadingData.cap; positivity

theorem Basics.div_log_le (h : 0 ≤ η) : η / log 2 ≤ 2 * η := by rw [div_le_iff₀ (by positivity)]; nlinarith [log_two_gt_d9]

theorem ReadingData.Sharp.nonneg {S : Set ℝ} (h : k.Sharp η S g) : 0 ≤ η := let ⟨_, _, l, _⟩ := h; le_trans (by positivity) l

theorem ReadingData.ent_le (k : ReadingData) (x : Ω → k.ι → ZMod k.B) : ent x ≤ k.bits := (ent_le_card x).trans k.bits_eq.ge

theorem ReadingData.Full.le_ent (h : k.Full n η) (s : Sized n c) : (k.cap - η) / log 2 ≤ ent (k.var c : Box D n → _) := by
  rw [← log_exp (k.cap - η)]
  refine logb_le_ent (exp_pos _) fun y => prob_dotProduct_le_of_progression s (k.read · = y) fun x c m => ?_
  grw [pr_zmod_val fun j => k.read (x + c * j / 2 ^ n) = y, h x c m y, ← exp_neg]; simp

theorem Sized.pr_dotProduct_near_int_le (s : Sized n c) (tame : k.Tame n) (l : k.ι) (h : 0 ≤ ε) :
    pr (fun x : Box D n => ∃ j : ℤ, |k.β l * (c ⬝ᵥ x.vec) - j| ≤ ε) ≤ 6 * ε + 3 * 2 ^ (-(n / 2 : ℝ)) := by
  refine prob_dotProduct_le_of_progression s (fun x => ∃ j : ℤ, |k.β l * x - j| ≤ ε) fun x c m => ?_
  have t := tame l
  obtain ⟨q, one, e⟩ := exists_root n
  simp only [rpow_neg zero_le_two, e, mul_add, mul_div_right_comm, ← mul_assoc] at m t ⊢
  have a : |k.β l * (c / q ^ 8)| = |k.β l| * (|c| / q ^ 8) := by rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < q ^ 8)]
  refine (Basics.pr_near_int_le ?_ h _).trans ?_
  · push_cast; grw [a, ← m.1, ← t.1]; simp only [e]; field_simp; exact one_le_pow₀ one
  · gcongr; grw [a, m.2, t.2]; field_simp; exact one

theorem lemma61 [Nonempty Ω] (tame : k.Tame n) (s : Sized n c) {ω : Ω → Box D n} (uniform : Uniform ω) {u : Ω → ℝ} (sharp : k.Sharp η (range u) g)
    (w : Ω → W) (e : W → ℝ) (rare : pr (fun x => 2 ^ (-(n / 2 : ℝ)) < |e (w x) - (c ⬝ᵥ (ω x).vec + u x * g)|) ≤ ε) :
    |given (fun x => k.var c (ω x)) w - given (fun x => k.shift (u x * g)) w| ≤ 1000 * (η + k.cap * (√ε + 2 ^ (-(n / 8 : ℝ)))) := by
  classical
  have p := sharp.nonneg
  have cap := cap_nonneg k
  obtain z | pos := cap.eq_or_lt
  · have (x : Ω → k.ι → ZMod k.B) : given x w = 0 :=
      le_antisymm (by simpa [ReadingData.bits, ← z] using (given_le_ent x w).trans (k.ent_le x)) (given_nonneg ..)
    rw [this, this, sub_self, abs_zero]; positivity
  have words : Fintype.card k.ι ≤ 2 * k.cap := by
    have : 1 < k.B := by exact_mod_cast (log_pos_iff (by positivity)).1 (pos_of_mul_pos_right pos (by positivity))
    grw [ReadingData.cap, ← show (2 : ℝ) ≤ k.B by exact_mod_cast this, ← log_two_gt_d9.le]; linarith [(Fintype.card k.ι).cast_nonneg (α := ℝ)]
  have some : 1 ≤ 2 * k.cap := words.trans' (Nat.one_le_cast.2 (Nat.cast_pos.1 (pos_of_mul_pos_left pos (by positivity))))
  obtain ⟨δ, δ0, few, near⟩ := sharp
  obtain ⟨q, one, pow⟩ := exists_root n
  simp only [rpow_neg zero_le_two, pow] at rare ⊢
  set E := fun x => (q ^ 4)⁻¹ < |e (w x) - (c ⬝ᵥ (ω x).vec + u x * g)|
  let d (l x) : ℝ := if E x then 0 else k.β l * (e (w x) - (c ⬝ᵥ (ω x).vec + u x * g)) + (k.β l * (u x * g) - round (k.β l * (u x * g)))
  let C (x l) : ℤ := ⌊k.β l * (c ⬝ᵥ (ω x).vec) + d l x⌋ - ⌊k.β l * (c ⬝ᵥ (ω x).vec)⌋
  have carry (l) : ent (C · l) ≤ 6 * (3 * (q⁻¹ + √δ)) := by
    have t := (tame l).2
    have P := s.pr_dotProduct_near_int_le tame l (ε := (q ^ 2)⁻¹ + min δ 1) (by positivity)
    rw [← uniform.prob_comp_eq] at P
    simp only [rpow_neg zero_le_two, pow] at t P
    refine (ent_carry_le (ε := (q ^ 2)⁻¹ + min δ 1) (by grw [← one, min_le_right]; norm_num) fun x => ?_).trans ?_
    · unfold d; split_ifs with h
      · rw [abs_zero]; positivity
      refine (abs_add_le ..).trans (add_le_add ?_ (le_min (near _ ⟨x, rfl⟩ l) ((abs_sub_round _).trans (by norm_num))))
      grw [abs_mul, t, not_lt.1 h]; apply le_of_eq; field_simp
    · gcongr; refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      grw [P, min_le_left, ← show q ^ 2 ≤ q ^ 4 from pow_le_pow_right₀ one (by norm_num), ← inv_pow]
      linarith [sq_sqrt δ0, show 0 ≤ q⁻¹ * √δ by positivity]
  let C' (x) := k.read (e (w x)) - (k.var c (ω x) + k.shift (u x * g))
  have cast (x) (h : ¬E x) : C' x = fun l => (C x l : ZMod k.B) := funext fun l => by
    have : k.β l * (c ⬝ᵥ (ω x).vec) + d l x = k.β l * e (w x) - round (k.β l * (u x * g)) := by simp only [d, h, ite_false]; ring
    simp [C, C', this, ReadingData.var, ReadingData.read, ReadingData.shift]; ring
  have F := given_le_of_carry_of_rare (k := C') (k' := fun _ => ()) C E le_rfl fun x y a b _ h => by rw [cast x a, cast y b, h]
  have := prob_nonneg₆ E
  grw [given_const, given_const, ← k.bits_eq, ReadingData.bits, div_log_le cap, ent_pi_le C, Finset.sum_le_card_nsmul _ _ _ fun l _ => carry l,
    Finset.card_univ, nsmul_eq_mul, sqrt_le_sqrt rare, prob_le_sqrt, rare] at F
  grw [abs_given_sub_le_ent C' w fun x y a b => ?_, F]
  · nlinarith [sqrt_nonneg ε, show 0 ≤ q⁻¹ by positivity]
  · simp only [C', a, sub_right_inj] at b
    constructor <;> intro h <;> simpa [h] using b

structure Crosses (n : ℕ) (c v : Fin D → ℝ) (g : ℝ) : Prop where
  pos : 0 < n
  dim : D ≤ (2 : ℝ) ^ (n / 8 : ℝ)
  sized : Sized n c
  le (i) : |v i| ≤ 2 ^ (n / 8 : ℝ)
  near : |c ⬝ᵥ v - g| ≤ (2 ^ (4 * n))⁻¹

variable {u : Push}

theorem Crosses.prob_crossing_le (h : Crosses n c v g) (small : ∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) :
    pr (fun x : Box D n × u.κ => 2 ^ (-(n / 2 : ℝ)) < |c ⬝ᵥ (u.var v x).vec - (c ⬝ᵥ x.1.vec + u.u x.2 * g)|) ≤ (4 * 2 ^ (-(n / 8 : ℝ))) ^ 2 := by
  obtain ⟨pos, dim, ⟨cl, -⟩, vl, near⟩ := h
  obtain ⟨q, one, pow⟩ := exists_root n
  have two : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two pos.ne'
  have N : ((4 ^ n : ℕ) : ℝ) = q ^ 16 := by simp [pow]
  simp only [rpow_neg zero_le_two, pow_mul' _ 4, pow] at dim cl vl near small two ⊢
  let E (j : ZMod (4 ^ n)) := ∃ m : ℤ, |((4 ^ n : ℕ) : ℝ)⁻¹ * j.val - m| ≤ 2 / q ^ 3
  have rare (i) : pr (fun x : Box D n × u.κ => E (x.1 i)) ≤ 16 / q ^ 3 := by
    refine ((uniform_fst.prob_comp_eq fun x : Box D n => E (x i)).trans ((Lens.apply (A := fun _ => ZMod (4 ^ n)) i).uniform.prob_comp_eq E)).trans_le ?_
    have := Basics.pr_near_int_le (N := 4 ^ n) (θ := ((4 ^ n : ℕ) : ℝ)⁻¹) (ε := 2 / q ^ 3) (by simp) (by positivity) 0
    simp only [zero_add] at this
    refine this.trans ?_
    grw [N, abs_of_pos (by positivity), ← show q ^ 3 ≤ q ^ 16 from pow_le_pow_right₀ one (by norm_num)]; field_simp; norm_num
  refine (prob_mono₇ fun x big => ?_).trans ((prob_exists_le₃ fun i (x : Box D n × u.κ) => E (x.1 i)).trans ?_)
  · by_contra far
    have err (i) : |((u.var v x).vec - x.1.vec - u.u x.2 • v) i| ≤ 1 / 2 / q ^ 8 := by
      have r := abs_sub_round (q ^ 8 * (u.u x.2 * v i))
      rw [abs_sub_comm] at r
      have e := val_add_eq (r := round (q ^ 8 * (u.u x.2 * v i))) ?_ (not_exists.1 far i)
      · simp only [Pi.sub_apply, Box.vec, Push.var, Box.move, Pi.smul_apply, smul_eq_mul, pow, e]
        convert div_le_div_of_nonneg_right r (abs_nonneg (q ^ 8)) using 1
        · rw [← abs_div]; congr 1; field_simp; ring
        · rw [abs_of_pos (by positivity)]
      · have := sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans r)
        grw [this, abs_mul, abs_mul, small, vl, N, abs_of_pos (by positivity)]; field_simp; linarith [one_le_pow₀ (n := 13) one]
    refine big.not_ge ?_
    grw [show c ⬝ᵥ (u.var v x).vec - (c ⬝ᵥ x.1.vec + u.u x.2 * g) = c ⬝ᵥ ((u.var v x).vec - x.1.vec - u.u x.2 • v) + u.u x.2 * (c ⬝ᵥ v - g) by
      simp; ring, abs_add_le, abs_dot_le cl err, dim, abs_mul, near, small]
    field_simp
    linarith [pow_le_pow_right₀ one (by norm_num : 22 ≤ 24), pow_le_pow_right₀ one (by norm_num : 8 ≤ 24)]
  · grw [Finset.sum_le_card_nsmul _ _ _ fun i _ => rare i, Finset.card_fin, nsmul_eq_mul, dim]; field_simp; norm_num

theorem Crosses.abs_given_sub_le (h : Crosses n c v g) (sharp : k.Sharp η (range u.u) g) (tame : k.Tame n) (small : ∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) :
    |given (fun x : Box D n × u.κ => k.var c x.1) (u.var v) - given (fun x : Box D n × u.κ => k.shift (u.u x.2 * g)) (u.var v)| ≤
      1000 * (η + k.cap * (5 * 2 ^ (-(n / 8 : ℝ)))) := by
  refine (lemma61 tame h.sized uniform_fst (u := u.u ∘ Prod.snd) (by rwa [Prod.snd_surjective.range_comp]) (u.var v) (c ⬝ᵥ ·.vec)
    (h.prob_crossing_le small)).trans_eq ?_
  rw [sqrt_sq (by positivity)]; ring

theorem Push.given_id (u : Push) (v : Fin D → ℝ) : given id (u.var v : Box D n × u.κ → _) = u.entropy / log 2 := by
  have : ent (u.var v : Box D n × u.κ → _) = _ :=
    ((uniform_equiv (Equiv.prodCongrLeft fun x : u.κ => Equiv.addRight (G := Box D n) fun i => round (2 ^ n * (u.u x • v) i))).ent_eq Prod.fst).trans
      uniform_fst.ent_self
  rw [Entropy.given_id, this, Fintype.card_prod, Nat.cast_mul, logb_mul (by positivity) (by positivity), add_sub_cancel_left]; rfl

theorem ReadingData.Silent.given_le (h : k.Silent η (range u.u) g) (tame : k.Tame n) (x : Crosses n c v g) (small : ∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) :
    given (fun x : Box D n × u.κ => k.var c x.1) (u.var v) ≤ 10000 * (η + k.cap * 2 ^ (-(n / 8 : ℝ))) := by
  have := (abs_le.1 (x.abs_given_sub_le h.sharp tame small)).2
  have p := h.sharp.nonneg
  have fin := toFinite ((fun u => k.shift (u * g)) '' range u.u)
  have pos := (ncard_pos fin).2 ((range_nonempty _).image _)
  have : given (fun x : Box D n × u.κ => k.shift (u.u x.2 * g)) (u.var v) ≤ 2 * η := by
    grw [given_le_ent, ent_le_of_mem (s := fin.toFinset) (by simp), ← ncard_eq_toFinset_card _ fin, logb, h.few, log_exp, div_log_le p]
  linarith [mul_nonneg (cap_nonneg k) (rpow_nonneg zero_le_two (-(n / 8 : ℝ)))]

theorem ReadingData.Audible.le_given (h : k.Audible η u g) (tame : k.Tame n) (x : Crosses n c v g) (small : ∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) :
    u.entropy / log 2 - 10000 * (η + k.cap * 2 ^ (-(n / 8 : ℝ))) ≤ given (fun x : Box D n × u.κ => k.var c x.1) (u.var v) := by
  have := (abs_le.1 (x.abs_given_sub_le h.sharp tame small)).1
  rw [← u.given_id (n := n) v, given_congr (k' := fun x => k.shift (u.u x.2 * g)) (c' := u.var v) ?_ fun _ _ => .rfl]
  · linarith [h.sharp.nonneg, mul_nonneg (cap_nonneg k) (rpow_nonneg zero_le_two (-(n / 8 : ℝ)))]
  refine fun x y e => ⟨by simp +contextual, fun s => Prod.ext (funext fun i => ?_) (h.injective s)⟩
  simpa [Push.var, Box.move, h.injective s] using congrFun e i

end FiniteCoverTheory.Isolation
