import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.HeckeCharacter
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.Foundations.Assembly.CriticalLine
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open GaussianFoundations GaussianFoundations.Statement Filter Complex NumberField
open Polynomial (X C)
open Units.dirichletUnitTheorem (w₀)
open QuaternionForms (frobTrace WeilReal)

def angles (p : Nat.Primes) : Multiset ℂ := if p.1 = 2 then 0 else (X ^ 2 - C (frobTrace curve p / √p : ℂ) * X + 1).roots

theorem prod_roots (t u : ℂ) : ((X ^ 2 - C t * X + 1).roots.map fun x => (1 - x * u)⁻¹).prod = (1 - t * u + u ^ 2)⁻¹ := by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 / 4 - 1) two_pos
  obtain ⟨a, b, rfl, m⟩ : ∃ a b, a + b = t ∧ a * b = 1 := ⟨t / 2 + r, t / 2 - r, by ring, by linear_combination -e⟩
  rw [show X ^ 2 - C (a + b) * X + 1 = (X - C a) * (X - C b) by rw [← C.map_one, ← m, map_add, map_mul]; ring,
    Polynomial.roots_mul (by simp [Polynomial.X_sub_C_ne_zero])]
  simp [← mul_inv, -mul_inv_rev]; linear_combination u ^ 2 * m

theorem completion (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] : Nonempty (Completion angles {1 / 2, 1 / 2 + 1}) := by
  obtain ⟨m, ξ, h⟩ := (char K).exists_xi_zero primitive rfl
  have shift (v) : (char K).shift v = 1 / 2 := by simp [Hecke.shift, Hecke.order, char]
  obtain rfl : m = 0 := by_contra fun n => by simpa [shift] using (h.power n).2
  obtain ⟨ε, sym⟩ := h.symm
  have line (s) := h.re_eq (GaussianFoundations.Main.hecke K _) (s := s)
  refine ⟨⟨0, by simp, 0, Real.exp (Real.log (char K).level / 2), Real.exp_pos _, ε, ?_, ξ, h.entire, line, sym, fun s l => ⟨(char K).series s, ?_, ?_⟩⟩⟩
  · have n : ξ 0 ≠ 0 := fun e => by simpa using line 0 e
    have a := congrArg (‖·‖) (sym 0)
    have b := congrArg (‖·‖) (sym 1)
    simp at a b
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).1 (mul_left_cancel₀ (norm_ne_zero_iff.2 n) (by linear_combination -a - ‖ε‖ * b))
  · refine (add_sub_cancel_right s (1 / 2) ▸ hasProd (K := K) (s := s + 1 / 2) (by simp; linarith)).congr_fun fun p => ?_
    unfold angles; split_ifs
    · rfl
    have n : (p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
    have sq : (√p : ℂ) ^ 2 = p := mod_cast Real.sq_sqrt p.1.cast_nonneg
    rw [prod_roots, neg_add, cpow_add _ _ n, cpow_neg _ (1 / 2), show (p : ℂ) ^ (1 / 2 : ℂ) = √p by
      rw [Real.sqrt_eq_rpow, ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl]
    congr 1
    generalize (√p : ℂ) = r at sq; generalize (p : ℂ) ^ (-s) = u; generalize (p : ℂ) = q at n sq; clear * - n sq; grind
  rw [h.eq l, Hecke.ofReal_cpow_eq (Real.exp_pos _), Real.log_exp]
  simp [Hecke.factor, Hecke.gamma, Fintype.prod_subsingleton _ (w₀ : InfinitePlace K), Hecke.gammaAt, shift, Finset.prod_range_succ, ← add_assoc,
    -Finset.prod_const]

theorem squares {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : ∃ x y : ℤ, p = x ^ 2 + y ^ 2 ∧ frobTrace curve p = 2 * x :=
  @exists_squares (CyclotomicField 4 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 4 ℚ) _ hp h

theorem trace_infinity {Z : Flow} {Λ : Local Z} (g : Λ.IsGlobal) {π : Z →ₜ* Matrix.unitaryGroup (Fin 2) ℂ} (det : ∀ z, (π z).1.det = 1)
    (tr : ∀ᶠ p in cofinite, (π (Λ.cls p)).1.trace = frobTrace curve p / √p) (u : ℂˣ) : (π (Λ.ι u)).1.trace = 2 * (u.1 / ‖u.1‖).re := by
  obtain ⟨ι, c, e⟩ := g
  obtain ⟨μ, h, ⟨A⟩⟩ := c.out π
  obtain ⟨B⟩ := @completion (CyclotomicField 4 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 4 ℚ)
  obtain rfl := A.unique B (by
    filter_upwards [tr, eventually_cofinite_ne ⟨2, Nat.prime_two⟩] with p tr n
    rw [angles, ite_eq_right fun e => n (Subtype.ext e), Matrix.charpoly_fin_two, tr, det, map_one]) h.re_nonneg (by norm_num)
  have p : WeilReal.phase (toWeil u) = u.1 / ‖u.1‖ := by
    refine congr($(re_add_im u.1) / ofReal $(?_))
    change ‖(u.1 : Quaternion ℝ)‖ = _
    simp [norm_eq_sqrt_real_inner (u.1 : Quaternion ℝ), Quaternion.inner_self, Quaternion.normSq_def', norm_def u.1, normSq_apply, sq, -inner_self_eq_norm_sq_to_K]
  have k := HasShifts.induced 0 one_pos
  simp only [ofReal_zero, zero_mul, sub_zero, Nat.cast_one] at k
  simpa [e, p] using congrFun (h.unique k) (toWeil u)

end FiniteCoverTheory.LemniscatePointCount
