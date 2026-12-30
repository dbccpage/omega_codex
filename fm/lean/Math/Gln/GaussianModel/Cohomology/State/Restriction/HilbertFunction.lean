import Gln.GaussianModel.Cohomology.Classes.Product.Ring
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Variety GaussianFoundations.Laurent Finset
variable {r : ℕ}

section
open PowerSeries
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

variable (r) in
def betti : (ℕ → ℝ) →ₗ[ℝ] ℝ⟦X⟧ := .mulLeft ℝ ((1 - X) ^ (r + 1)) ∘ₗ
  ⟨⟨fun H => mk fun t => if r ≤ t then H t else 0, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩

theorem coeff_betti (H t) : (betti r H * (invOneSubPow ℝ (r + 1)).1).coeff t = if r ≤ t then H t else 0 := by
  rw [betti, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_right_comm, ← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, one_mul]
  exact coeff_mk (R := ℝ) t fun t => if r ≤ t then H t else 0

variable (r) in
def total (γ : ℕ → E) : (ℕ → ℝ) →ₗ[ℝ] E := ∑ j ∈ range (r + (r + 2)), (coeff (R := ℝ) j ∘ₗ betti r).smulRight (γ j)

theorem total_apply (γ : ℕ → E) (H) : total r γ H = ∑ j ∈ range (r + (r + 2)), (betti r H).coeff j • γ j := by simp [total]

theorem total_ne_zero {p : Polynomial ℝ} (l : p.natDegree ≤ r) (c : p.coeff r ≠ 0) : total r (fun _ => (1 : ℝ)) (fun t => p.eval ↑t) ≠ 0 := by
  have step (g : ℝ⟦X⟧) (n) : ((1 - X) * g).coeff (n + 1) = g.coeff (n + 1) - g.coeff n := by simp [sub_mul]
  have sum (g : ℝ⟦X⟧) (n) : ∑ j ∈ range (n + 1), ((1 - X) * g).coeff j = g.coeff n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, step]; ring
  have diff (i t : ℕ) (l : r ≤ t) : ((1 - X) ^ i * PowerSeries.mk fun t : ℕ => if r ≤ t then p.eval (t : ℝ) else 0 : ℝ⟦X⟧).coeff (t + i) = (fwdDiff 1)^[i] p.eval t := by
    induction i generalizing t with
    | zero => simp [l]
    | succ i ih => rw [pow_succ', mul_assoc, ← add_assoc, step, add_right_comm, ih t l, ih _ (by omega), Function.iterate_succ_apply', Nat.cast_succ]; rfl
  rw [total_apply, show r + (r + 2) = r + 1 + r + 1 by omega]
  simp only [betti, LinearMap.comp_apply, LinearMap.mulLeft_apply, pow_succ', mul_assoc, smul_eq_mul, mul_one, sum]
  refine (diff r _ r.le_succ).trans_ne ?_
  obtain rfl := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l c
  rw [p.fwdDiff_iter_degree_eq_factorial]
  exact mul_ne_zero c (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

end

open Polynomial in
theorem exists_inverse {k : Type} [Field k] (Y : Variety k) [Y.Projective] [Y.IsSmooth] (h : Y.G) (a : ℕ → ℕ) (H : ℕ → ℝ) :
    ∃ C : ℝ, ∀ (R : Type) [OpField R] [Algebra k R], total r (fun _ => (1 : ℝ)) H ≠ 0 → ∃ y : ClassSpace Y R, total r (fun j => ClassSpace.twist (a j • h) 1) H * y = 1 ∧ ‖y‖ ≤ C := by
  by_cases z : total r (fun _ => (1 : ℝ)) H = 0
  · exact ⟨0, fun _ _ _ n => (n z).elim⟩
  obtain ⟨u, v, e⟩ := ((irreducible_X_sub_C (1 : ℝ)).coprime_iff_not_dvd (n := total r (fun j => X ^ a j) H)).2
    (by rw [dvd_iff_isRoot]; simpa [total_apply, eval_finsetSum] using z) |>.neg_left.pow_left (m := Y.dim + 1)
  obtain ⟨c, -, one⟩ := ClassSpace.exists_norm_ord_le (X := Y) (M := Y.O) ⟨⊤, Module.Finite.fg_top, fun m => Subsingleton.elim 0 m ▸ zero_mem _⟩
  choose b pos le using fun i : ℕ => ClassSpace.exists_norm_twist_le (i • h)
  refine ⟨∑ i ∈ range (v.natDegree + 1), ‖v.coeff i‖ * (b i * c), fun R _ _ _ => ?_⟩
  have pow (i : ℕ) : ClassSpace.twist h (1 : ClassSpace Y R) ^ i = ClassSpace.twist (i • h) 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, ← ClassSpace.twist_eq_mul, ClassSpace.twist_twist, succ_nsmul]
  have nil (i : ℕ) : (1 - ClassSpace.twist h (1 : ClassSpace Y R)) ^ i = ((1 - ClassSpace.twist h : ClassSpace Y R →L[ℝ] _) ^ i) 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', ih, sub_mul, one_mul, ← ClassSpace.twist_eq_mul]; rfl
  refine ⟨aeval (ClassSpace.twist h 1) v, ?_, ?_⟩
  · rw [mul_comm]
    simpa [nil, ClassSpace.one_sub_twist_pow h (show Y.dim < Y.dim + 1 by omega), total_apply, pow] using congrArg (aeval (ClassSpace.twist h (1 : ClassSpace Y R))) e
  · rw [aeval_eq_sum_range]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, pow]; gcongr
    exact (le i R 1).trans (mul_le_mul_of_nonneg_left (one R) (pos i))

end GaussianCohomology.State.Restrict
