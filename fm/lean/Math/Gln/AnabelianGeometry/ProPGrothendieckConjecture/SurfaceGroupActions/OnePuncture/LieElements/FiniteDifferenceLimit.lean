import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Filter Topology fwdDiff
variable {p : ℕ} [Fact p.Prime]
theorem exists_tendsto_inv_pow_mul_choose (i : ℕ) : ∃ a : ℚ_[p], Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ * ((p ^ k).choose (i + 1) : ℕ)) atTop (𝓝 a) := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t := ((((descPochhammer ℚ_[p] i).comp (Polynomial.X - 1)).continuous.tendsto _).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p)))).div_const ((i + 1).factorial : ℚ_[p])
  refine ⟨_, t.congr fun k => ?_⟩
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_pow, mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ p0)]
  rfl
theorem fwdDiff_iter_eq_zero_of_le {V : Type} [AddCommGroup V] {s : ℕ → V} {n m : ℕ} (h : (Δ_[1])^[n] s = 0) (l : n ≤ m) : (Δ_[1])^[m] s = 0 := by
  induction l with
  | refl => exact h
  | step _ b => rw [Function.iterate_succ_apply', b]; exact fwdDiff_const 1 0
theorem smul_sub_eq_sum_choose_fwdDiff {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {s : ℕ → V} {n : ℕ} (h : (Δ_[1])^[n] s = 0) (r : ℚ_[p]) (m : ℕ) :
    r • (s m - s 0) = ∑ i ∈ Finset.range n, (r * (m.choose (i + 1) : ℕ)) • (Δ_[1])^[i + 1] s 0 := by
  have e := shift_eq_sum_fwdDiff_iter 1 s m 0
  rw [zero_add, smul_eq_mul, mul_one, Finset.sum_range_succ'] at e
  simp only [mul_smul, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  congr 1
  rw [e]
  simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero, id, add_sub_cancel_right]
  rw [Finset.sum_subset (Finset.range_mono (Nat.le_add_right m n)), Finset.sum_subset (Finset.range_mono (Nat.le_add_left n m))]
  · intro i _ b
    rw [fwdDiff_iter_eq_zero_of_le h (by simp at b; omega), Pi.zero_apply, smul_zero]
  · intro i _ b
    rw [Nat.choose_eq_zero_of_lt (by simp at b; omega), zero_smul]
theorem fwdDiff_iter_comp_addMonoidHom {V W : Type} [AddCommGroup V] [AddCommGroup W] (T : V →+ W) (n : ℕ) (s : ℕ → V) : (Δ_[1])^[n] (T ∘ s) = T ∘ (Δ_[1])^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n a => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← a]; congr 1; exact funext fun t => (map_sub T _ _).symm
theorem fwdDiff_iter_mul_eq_zero {R : Type} [Ring R] (n : ℕ) : ∀ (a b : ℕ) (s t : ℕ → R), a + b = n → (Δ_[1])^[a] s = 0 → (Δ_[1])^[b] t = 0 → (Δ_[1])^[n] (s * t) = 0 := by
  induction n with
  | zero => intro a b s t e h _; obtain rfl : a = 0 := by omega
            exact (congrArg (· * t) h).trans (zero_mul _)
  | succ n ih =>
    rintro (_ | a) b s t e h k
    · exact fwdDiff_iter_eq_zero_of_le (n := 0) ((congrArg (· * t) h).trans (zero_mul _)) (Nat.zero_le _)
    rcases b with _ | b
    · exact fwdDiff_iter_eq_zero_of_le (n := 0) ((congrArg (s * ·) k).trans (mul_zero _)) (Nat.zero_le _)
    rw [Function.iterate_succ_apply, show Δ_[1] (s * t) = Δ_[1] s * (fun r => t (r + 1)) + s * Δ_[1] t from funext fun r => by simp [fwdDiff, sub_mul, mul_sub],
      fwdDiff_iter_add, ih a (b + 1) _ _ (by omega) h (funext fun r => by rw [fwdDiff_iter_comp_add, k]; rfl), ih (a + 1) b _ _ (by omega) h k, add_zero]
theorem fwdDiff_iter_pow_eq_sub_one_pow_mul {R : Type} [Ring R] (U : R) (n : ℕ) : (Δ_[1])^[n] (U ^ ·) = fun t : ℕ => (U - 1) ^ n * U ^ t := by
  induction n with
  | zero => simp
  | succ n a => rw [Function.iterate_succ_apply', a]; exact funext fun t => by simp only [fwdDiff, pow_succ (U - 1), pow_succ' U]; noncomm_ring
variable {Q : Type} [Group Q]
theorem fwdDiff_iter_two_sided_pow_eq_zero {A : Type} [AddCommGroup A] (a b : Q) (n : ℕ) : ∀ f : Q → A, (∀ l : List Q, l.length = n → IteratedDifference₂ l f = 0) → ∀ y, (Δ_[1])^[n] (fun t : ℕ => f (a ^ t * y * b ^ t)) = 0 := by
  induction n with
  | zero => intro f h y; exact funext fun t => congrFun (h [] rfl) _
  | succ n ih =>
    intro f h y
    have e : ∀ l y, IteratedDifference₂ l (fun x => f (a * x * b) - f x) y = IteratedDifference₂ (l ++ [a]) f (y * b) + (IteratedDifference₂ l f (y * b) - IteratedDifference₂ l f y) := fun l => by
      induction l with
      | nil => intro y; simp [IteratedDifference₂, mul_assoc]
      | cons x l i => intro y; simp only [IteratedDifference₂, List.cons_append, i, ← mul_assoc]; abel
    rw [Function.iterate_succ_apply, ← ih (fun x => f (a * x * b) - f x) (fun l k => funext fun y => ?_) y]
    · congr 1; exact funext fun t => by simp only [fwdDiff, pow_succ b, pow_succ' a, mul_assoc]
    · have := congrFun (h ((y * b * y⁻¹) :: l) (by simp [k])) y
      simp only [IteratedDifference₂, inv_mul_cancel_right] at this
      rw [e, this, h _ (by simp [k])]; simp
theorem tendsto_inv_pow_mul_sub_finsupp_sum (y : Q) (n : ℕ) : ∃ l : Q →₀ ℚ_[p], ∀ (G : ℕ → Q → ℂ_[p]) (g : Q → ℂ_[p]), (∀ v, Tendsto (G · v) atTop (𝓝 (g v))) → (∀ k, (Δ_[1])^[n] (fun t : ℕ => G k (y ^ t)) = 0) →
    Tendsto (fun k => ((p : ℂ_[p]) ^ k)⁻¹ * (G k (y ^ p ^ k) - G k 1)) atTop (𝓝 (l.sum fun v r => r • g v)) := by
  choose a ha using exists_tendsto_inv_pow_mul_choose (p := p)
  let s : ℕ → Q →₀ ℚ_[p] := fun t => .single (y ^ t) 1
  refine ⟨∑ i ∈ Finset.range n, a i • (Δ_[1])^[i + 1] s 0, fun G g t h => ?_⟩
  rw [← Finsupp.linearCombination_apply, map_sum]
  simp only [map_smul]
  refine (tendsto_finsetSum _ fun i _ => (ha i).smul (g := fun k => Finsupp.linearCombination ℚ_[p] (G k) ((Δ_[1])^[i + 1] s 0)) ?_).congr fun k => ?_
  · exact tendsto_finsetSum _ fun v _ => (t v).const_smul _
  · have := smul_sub_eq_sum_choose_fwdDiff (h k) ((p : ℚ_[p]) ^ k)⁻¹ (p ^ k)
    rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, pow_zero] at this
    rw [this, show (fun t : ℕ => G k (y ^ t)) = (Finsupp.linearCombination ℚ_[p] (G k)).toAddMonoidHom ∘ s from funext fun t => by simp [s]]
    simp only [fwdDiff_iter_comp_addMonoidHom]
    rfl
theorem tendsto_pow_of_iterate_fwdDiff_eq_zero {s : ℕ → ℂ_[p]} {n : ℕ} (h : (Δ_[1])^[n] s = 0) : Tendsto (fun k => s (p ^ k)) atTop (𝓝 (s 0)) := by
  obtain ⟨l, t⟩ := tendsto_inv_pow_mul_sub_finsupp_sum (p := p) (Multiplicative.ofAdd (1 : ℤ)) n
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one)).mul
    (t (fun _ v => s v.toAdd.toNat) _ (fun _ => tendsto_const_nhds) fun _ => by simpa using h)).add_const (s 0)
  simp only [mul_inv_cancel_left₀ (pow_ne_zero _ p0), toAdd_pow, toAdd_ofAdd, nsmul_one, Int.toNat_natCast, toAdd_one, Int.toNat_zero, sub_add_cancel, zero_mul, zero_add] at this
  exact this
end ProPGrothendieck.SurfaceGroupOuterActions.K
