import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.CubeFace
import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open Entropy Set Blocks Real Matrix

variable {n D r₁ r₂ n' n'' : ℕ} {B : Blocks n} {Q Q' G θ a p η g : ℝ} {i : Fin D} {v c : Fin D → ℝ} {S : Set ℝ}

structure Along (i : Fin D) (Q G : ℝ) (v : Fin D → ℝ) : Prop where
  mem : v i ∈ Icc 2⁻¹ G
  le : ∀ j ≠ i, |v j / v i| ≤ (Q ^ 33)⁻¹

structure Blocks.IsRange (B : Blocks n) (Q Q' : ℝ) (r₁ r₂ n' n'' : ℕ) : Prop where
  lt : r₁ < r₂
  top : r₂ ≤ B.R
  low : B.e r₁ = n + n'
  high : B.e r₂ = n + n''
  len : ∀ r ∈ Ico r₁ r₂, 2 ^ B.len r ∈ Icc (Q ^ 10) (Q ^ 22)
  next : Q' ^ 10 ≤ 2 ^ B.len r₂

def IsSweptSet (S : Set ℝ) (θ : ℝ) (n'' : ℕ) : Prop := ∀ x ∈ Icc (0 : ℝ) (2 ^ (n'' + 1)), ∃ u ∈ S, |u - x| ≤ θ

abbrev slide (B : Blocks n) (r₁ r₂ : ℕ) (i : Fin D) (u : ℤ → ℝ) (v : Fin D → ℝ) : Slide D B := ⟨r₁, r₂, i, fun a j => round (2 ^ n * (u a * v j))⟩

theorem Blocks.IsRange.le (R : B.IsRange Q Q' r₁ r₂ n' n'') : n' ≤ n'' ∧ n'' ≤ n := by
  have a := B.mono R.lt; have b := B.mono.monotone R.top
  rw [R.high] at a b; rw [R.low] at a; rw [B.top] at b; omega

theorem Blocks.IsRange.exists_slide (R : B.IsRange Q Q' r₁ r₂ n' n'') (q : 4 ≤ Q) (h : Along i Q G v) (s : IsSweptSet S θ n'')
    (fine : (θ * G + 1) * Q ^ 11 ≤ 2 ^ n') : ∃ u : ℤ → ℝ, (∀ a, u a ∈ S ∧ |u a| ≤ 2 ^ (n + 2)) ∧ (slide B r₁ r₂ i u v).Accurate (Q ^ 10)⁻¹ := by
  have vi : 0 < v i := by linarith [h.mem.1]
  have q0 : 0 < Q := by linarith
  have q1 : 1 ≤ Q := by linarith
  have N := B.cast_N_pos
  have mem (a) (m : a ∈ Icc 0 (B.N r₂)) : a / (2 ^ n * v i) ∈ Icc (0 : ℝ) (2 ^ (n'' + 1)) := by
    obtain ⟨x, y⟩ := m
    rw [Blocks.N, R.high] at y; rify at x y
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (2 : ℝ) ^ (n + n'') / (2 ^ n * 2⁻¹) := by gcongr; exact h.mem.1
      _ = _ := by field_simp; ring
  choose u um near using fun a : ℤ => s _ (projIcc 0 (2 ^ (n'' + 1)) (by positivity) (a / (2 ^ n * v i))).2
  have θ0 : 0 ≤ θ := (abs_nonneg _).trans (near 0)
  have key (a) (m : a ∈ Icc 0 (B.N r₂)) (j) {r} (l : r₁ ≤ r) : |round (2 ^ n * (u a * v j)) - v j / v i * a| ≤ (Q ^ 10)⁻¹ * B.N r / 4 := by
    have e := near a; rw [projIcc_of_mem _ (mem a m)] at e
    have vj : |v j| ≤ G := le_trans (by
      obtain rfl | ne := eq_or_ne j i
      · exact (abs_of_pos vi).le
      · have := (h.le j ne).trans (inv_le_one_of_one_le₀ (one_le_pow₀ q1)); rwa [abs_div, abs_of_pos vi, div_le_one vi] at this) h.mem.2
    calc _ ≤ |round (2 ^ n * (u a * v j)) - 2 ^ n * (u a * v j)| + |2 ^ n * ((u a - a / (2 ^ n * v i)) * v j)| :=
          (abs_sub_le _ (2 ^ n * (u a * v j)) _).trans_eq (by congr 2; field_simp)
      _ ≤ 2 ^ n + 2 ^ n * (θ * G) := add_le_add (by rw [abs_sub_comm]; exact (abs_sub_round _).trans (le_trans (by norm_num) (one_le_pow₀ one_le_two)))
          (by rw [abs_mul, abs_mul, abs_of_pos (by positivity)]; gcongr)
      _ ≤ 2 ^ n * (2 ^ n' / Q ^ 11) := by rw [← mul_one_add, add_comm]; gcongr; rwa [le_div_iff₀ (by positivity)]
      _ = (Q ^ 10)⁻¹ * B.N r₁ / Q := by rw [Blocks.N, R.low]; push_cast; field_simp; ring
      _ ≤ _ := by have := N r; gcongr; exact B.N_le l
  have tilt {j} (ne : j ≠ i) {x : ℝ} {r} (l : |x| ≤ Q ^ 22 * B.N r) : |v j / v i * x| ≤ (Q ^ 10)⁻¹ * B.N r / 4 := by
    have := N r
    calc _ ≤ (Q ^ 33)⁻¹ * (Q ^ 22 * B.N r) := by rw [abs_mul]; gcongr; exact h.le j ne
      _ = (Q ^ 10)⁻¹ * B.N r / Q := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨u, fun a => ⟨um a, ?_⟩, R.lt, R.top, fun r m => inv_anti₀ (by positivity) (R.len r m).1, fun a m => ?_, fun j ne a m => ?_,
    fun j ne r l a m b m' d => ?_⟩
  · have x := abs_le.1 (near a)
    obtain ⟨y, z⟩ := (projIcc (0 : ℝ) (2 ^ (n'' + 1)) (by positivity) (a / (2 ^ n * v i))).2
    have : (2 : ℝ) ^ n' ≤ 2 ^ n'' := pow_le_pow_right₀ one_le_two R.le.1
    have : (2 : ℝ) ^ n'' ≤ 2 ^ n := pow_le_pow_right₀ one_le_two R.le.2
    have := mul_le_mul_of_nonneg_left (h.mem.1.trans h.mem.2) θ0
    have := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ q1)).trans fine
    rw [abs_le, pow_add]; constructor <;> linarith [pow_succ (2 : ℝ) n'']
  · have x := key a m i le_rfl
    rw [div_self vi.ne'] at x; rw [abs_le] at x ⊢; push_cast; constructor <;> linarith
  · have x := key a m j R.lt.le
    have y := tilt ne (x := a) (r := r₂) (le_trans (by norm_cast; exact (abs_of_nonneg m.1).trans_le m.2) (le_mul_of_one_le_left (N _).le (one_le_pow₀ q1)))
    rw [abs_le] at x y ⊢; dsimp only; constructor <;> linarith
  · have x := key a m j l.1
    have y := key b m' j l.1
    have z := tilt ne (x := a - b) (r := r) (le_trans (by rw [N_succ] at d; exact_mod_cast d) (mul_le_mul_of_nonneg_right (R.len r l).2 (N r).le))
    rw [abs_le] at x y z ⊢; push_cast; constructor <;> linarith

variable {Ω W : Type} [Fintype Ω] {ω : Ω → Box D n} {w : Ω → W} {u : Ω → ℝ}

def Decodes (w : Ω → W) (ω : Ω → Box D n) (u : Ω → ℝ) (v : Fin D → ℝ) (a p : ℝ) : Prop := ∃ (α : Type) (err : Ω → α) (Bad : Ω → Prop),
  given err w ≤ a ∧ pr Bad ≤ p ^ 2 ∧ ∀ x y, ¬Bad x → ¬Bad y → w x = w y → err x = err y →
    ∀ j, (ω x j).val + round (2 ^ n * (u x * v j)) = (ω y j).val + round (2 ^ n * (u y * v j))

theorem Blocks.IsRange.decodes (R : B.IsRange Q Q' r₁ r₂ n' n'') (q : 10 * D ≤ Q) (q' : 10 * D ≤ Q') {u : ℤ → ℝ}
    (h : (slide B r₁ r₂ i u v).Accurate (Q ^ 10)⁻¹) :
    Decodes (slide B r₁ r₂ i u v).var Prod.fst (fun x => u ((slide B r₁ r₂ i u v).ζ r₁ x)) v (n'' / Q ^ 3) ((Q ^ 4)⁻¹ + (Q' ^ 4)⁻¹) := by
  have d : (1 : ℝ) ≤ D := by exact_mod_cast i.pos
  have q0 : 0 < Q := by linarith
  have q0' : 0 < Q' := by linarith
  have small {Q x : ℝ} (q : 1 ≤ Q) (l : x ≤ Q) : x * (Q ^ 10)⁻¹ ≤ (Q ^ 4)⁻¹ ^ 2 := by
    calc _ ≤ Q ^ 2 * (Q ^ 10)⁻¹ := by gcongr; nlinarith
      _ = _ := by field_simp
  obtain ⟨α, err, Bad, x, y, z⟩ := h.exists_decode
  refine ⟨α, err, Bad, x.trans ?_, y.trans ?_, z⟩
  · have s := small (by linarith) q
    have t : (Q ^ 4)⁻¹ ^ 2 ≤ (Q ^ 4)⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) two_ne_zero
    calc _ ≤ n'' * (Q / 4 * (3 * (Q ^ 4)⁻¹ + (Q ^ 4)⁻¹)) := by
          gcongr
          exacts [by dsimp only; rw [R.low, R.high]; omega, by linarith, sqrt_le_iff.2 ⟨by positivity, s⟩, s.trans t]
      _ = _ := by field_simp; ring
  · have a := small (Q := Q) (x := 8 * D) (by linarith) (by linarith)
    have b := small (Q := Q') (x := 4 * D) (by linarith) (by linarith)
    have c : 4 * D / (2 : ℝ) ^ B.len r₂ ≤ 4 * D * (Q' ^ 10)⁻¹ := by rw [div_eq_mul_inv]; gcongr; exact R.next
    have : 0 ≤ (Q ^ 4)⁻¹ * (Q' ^ 4)⁻¹ := by positivity
    dsimp only; linarith

variable [Nonempty Ω] {k : ReadingData}

theorem Decodes.given_le (h : Decodes w ω u v a p) (p0 : 0 ≤ p) (uniform : Uniform ω) (m : ∀ x, u x ∈ S ∧ |u x| ≤ 2 ^ (n + 2)) (two : 2 ≤ n) (tame : k.Tame n)
    (cross : Crosses n c v g) (silent : k.Silent η S g) :
    given (fun x => k.var c (ω x)) w ≤ a + 1002 * η + 1000 * k.cap * (p + 2 ^ (-(n / 8 : ℝ))) := by
  classical
  obtain ⟨α, err, Bad, ha, hp, same⟩ := h
  let X (x : Ω) : ℝ := ∑ j, c j * (((ω x j).val + round (2 ^ n * (u x * v j)) : ℤ) / 2 ^ n)
  have near (x) : |X x - (c ⬝ᵥ (ω x).vec + u x * g)| ≤ 2 ^ (-(n / 2 : ℝ)) := by
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast two
    calc _ = |∑ j, c j * ((round (2 ^ n * (u x * v j)) - 2 ^ n * (u x * v j)) / 2 ^ n) + u x * (c ⬝ᵥ v - g)| := by
          rw [mul_sub, ← add_sub_assoc, ← sub_sub]; congr 2
          simp only [X, dotProduct, Box.vec, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Int.cast_add, Int.cast_natCast]
          exact Finset.sum_congr rfl fun j _ => by field_simp; ring
      _ ≤ ∑ _j : Fin D, 2 ^ (n / 8 : ℝ) * (1 / 2 / 2 ^ n : ℝ) + 2 ^ (n + 2) * (2 ^ (4 * n))⁻¹ := by
          refine (abs_add_le ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)) ?_)
          · rw [abs_mul, abs_div, abs_sub_comm, abs_of_pos (a := 2 ^ n) (by positivity)]
            exact mul_le_mul (cross.sized.le j) (div_le_div_of_nonneg_right (abs_sub_round _) (by positivity)) (by positivity) (by positivity)
          · rw [abs_mul]; exact mul_le_mul (m x).2 cross.near (by positivity) (by positivity)
      _ ≤ 2 ^ (n / 8 : ℝ) * (2 ^ (n / 8 : ℝ) * (1 / 2 / 2 ^ n : ℝ)) + 2 ^ (n + 2) * (2 ^ (4 * n))⁻¹ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; gcongr; exact cross.dim
      _ = (2 ^ (n / 8 + n / 8 - n : ℝ) + 2 ^ ((n + 3 : ℕ) - (4 * n : ℕ) : ℝ)) / 2 := by
          simp only [rpow_sub two_pos, rpow_add two_pos, rpow_natCast]; field_simp; ring
      _ ≤ (2 ^ (-(n / 2 : ℝ)) + 2 ^ (-(n / 2 : ℝ))) / 2 := by gcongr <;> push_cast <;> linarith
      _ = _ := by ring
  let e (s : W × α) : ℝ := X (Classical.epsilon fun y => ¬Bad y ∧ (w y, err y) = s)
  obtain ⟨ε, ε0, le, sharp⟩ := silent.sharp
  have main := lemma61 tame cross.sized uniform (u := u) (η := η) (g := g) ⟨ε, ε0, le, forall_mem_range.2 fun x => sharp _ (m x).1⟩ (fun x => (w x, err x)) e
    ((prob_mono₇ fun x far => by_contra fun good => far.not_ge <| by
      obtain ⟨a, b⟩ := Classical.epsilon_spec (p := fun y => ¬Bad y ∧ (w y, err y) = (w x, err x)) ⟨x, good, rfl⟩
      simpa only [e, X, same _ x a good (congrArg Prod.fst b) (congrArg Prod.snd b)] using near x).trans hp)
  rw [sqrt_sq p0] at main
  have shift : ent (fun x => k.shift (u x * g)) ≤ 2 * η := by
    have η0 : 0 ≤ η := le_trans (by positivity) le
    have f := toFinite ((fun u => k.shift (u * g)) '' S)
    have mem (x) : k.shift (u x * g) ∈ f.toFinset := f.mem_toFinset.2 ⟨_, (m x).1, rfl⟩
    refine (ent_le_of_mem mem).trans ((logb_le_logb_of_le one_lt_two (by exact_mod_cast Finset.card_pos.2 ⟨_, mem Classical.ofNonempty⟩)
      (ncard_eq_toFinset_card _ f ▸ silent.few)).trans ?_)
    rw [logb, log_exp, div_le_iff₀ (log_pos one_lt_two)]; nlinarith [log_two_gt_d9]
  have more : given (fun x => (w x, err x)) w ≤ given err w := given_mono (fun x y a b => by rw [a, b]) fun _ _ => id
  linarith [(abs_le.1 main).2, given_triangle (fun x => k.var c (ω x)) (fun x => (w x, err x)) w, given_le_ent (fun x => k.shift (u x * g)) fun x => (w x, err x)]

omit [Nonempty Ω] in
theorem Decodes.given_move (h : Decodes w ω u v a p) (p0 : 0 ≤ p) : given (fun x => (ω x).move (u x • v)) w ≤ a + 3 * p + p ^ 2 * (D * (2 * n)) := by
  obtain ⟨α, err, Bad, ha, hp, same⟩ := h
  refine (given_le_of_carry_of_rare err Bad hp fun x y a b c d => funext fun j => ?_).trans ?_
  · simpa [Box.move] using congrArg (Int.cast : ℤ → ZMod (4 ^ n)) (same x y a b c d j)
  · rw [sqrt_sq p0, show Nat.card (Box D n) = (2 ^ (2 * n)) ^ D by simp [pow_mul]]; simpa [logb_pow] using ha

end FiniteCoverTheory.Isolation.Dither
