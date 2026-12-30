import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
variable {Q : Type} [AddCommGroup Q] {l : ℕ}
variable (Q l) in
def shT : AddSubgroup (ℕ → Q) where
  carrier := Tk Q l
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' a b := ⟨by simp [a.1, b.1], fun n => by simp [a.2 n, b.2 n]⟩
  neg_mem' a := ⟨by simp [a.1], fun n => by simp [a.2 n]⟩
theorem sh_pow {x : ℕ → Q} (h : x ∈ Tk Q l) (m n : ℕ) : l ^ n • x (m + n) = x m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, h.2, ih]
theorem norm_prime_pow_smul [Fact l.Prime] (n : ℕ) (a : ℂ_[l]) : ‖l ^ n • a‖ = ‖a‖ * (l : ℝ)⁻¹ ^ n := by
  have : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.norm_p]
  rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, this, mul_comm]
theorem sh_holds : SH := by
  rintro Q _ l _ c ⟨B, h⟩
  let φ : shT Q l →+ ℂ_[l] := .mk' (fun x => c x) fun x y => (h _ x.2).2 _ y.2
  refine ⟨B, fun n x a y b => ?_⟩
  have m : x - y ∈ Tk Q l := (shT Q l).sub_mem a b
  have e : c (x - y) = c x - c y := map_sub φ ⟨x, a⟩ ⟨y, b⟩
  refine ⟨m, e, fun o => ?_⟩
  have w : (fun k => (x - y) (k + n)) ∈ Tk Q l := ⟨by simp [o], fun k => by simpa only [add_right_comm k 1] using m.2 (k + n)⟩
  rw [← e, show c (x - y) = l ^ n • c _ from (congrArg c (funext fun k => (sh_pow m k n).symm)).trans (map_nsmul φ (l ^ n) ⟨_, w⟩), norm_prime_pow_smul]
  exact mul_le_mul_of_nonneg_right (h _ w).1 (by positivity)
end ProPGrothendieck.GrothendieckReductions.S
