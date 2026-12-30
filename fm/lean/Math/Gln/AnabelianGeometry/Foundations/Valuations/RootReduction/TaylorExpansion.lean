import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Congruences
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G
namespace ValuationTaylorExpansion

open Polynomial

variable {E : Type} [Field E] (p : ℕ) [Fact p.Prime]

def IsFrobeniusPowerFixed (a : E) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a

variable {p}

theorem k_zero : IsFrobeniusPowerFixed p (0 : E) :=
  ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩

theorem k_one : IsFrobeniusPowerFixed p (1 : E) := ⟨1, le_rfl, one_pow _⟩

theorem k_pow {a : E} (ha : IsFrobeniusPowerFixed p a) (k : ℕ) : IsFrobeniusPowerFixed p (a ^ k) := by
  obtain ⟨n, hn, h⟩ := ha
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

variable [CharP E p]

theorem k_add {a b : E} (ha : IsFrobeniusPowerFixed p a) (hb : IsFrobeniusPowerFixed p b) : IsFrobeniusPowerFixed p (a + b) :=
  (rc1KRing_holds p E a b ha hb).1

theorem k_mul {a b : E} (ha : IsFrobeniusPowerFixed p a) (hb : IsFrobeniusPowerFixed p b) : IsFrobeniusPowerFixed p (a * b) :=
  (rc1KRing_holds p E a b ha hb).2.1

theorem k_neg {a : E} (ha : IsFrobeniusPowerFixed p a) : IsFrobeniusPowerFixed p (-a) :=
  (rc1KRing_holds p E a a ha ha).2.2

theorem k_sub {a b : E} (ha : IsFrobeniusPowerFixed p a) (hb : IsFrobeniusPowerFixed p b) : IsFrobeniusPowerFixed p (a - b) := by
  rw [sub_eq_add_neg]; exact k_add ha (k_neg hb)

theorem k_nat (n : ℕ) : IsFrobeniusPowerFixed p (n : E) := by
  induction n with
  | zero => simpa using (k_zero (p := p) (E := E))
  | succ n ih => push_cast; exact k_add ih k_one

theorem k_eval (P : E[X]) (hP : ∀ k, IsFrobeniusPowerFixed p (P.coeff k)) {a : E} (ha : IsFrobeniusPowerFixed p a) :
    IsFrobeniusPowerFixed p (P.eval a) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_induction _ (IsFrobeniusPowerFixed p) (fun _ _ h1 h2 => k_add h1 h2) k_zero
    fun i _ => k_mul (hP i) (k_pow ha i)

theorem k_deriv (P : E[X]) (hP : ∀ k, IsFrobeniusPowerFixed p (P.coeff k)) (k : ℕ) :
    IsFrobeniusPowerFixed p ((derivative P).coeff k) := by
  rw [coeff_derivative]
  exact k_mul (hP _) (by simpa using k_add (k_nat (p := p) (E := E) k) k_one)

theorem k_root (Q : E[X]) (hQ : Q ≠ 0) (hc : ∀ k, IsFrobeniusPowerFixed p (Q.coeff k)) {a : E}
    (ha : Q.eval a = 0) : IsFrobeniusPowerFixed p a :=
  rc1Closed_holds p E Q hQ hc a ha

variable (W : ValuationSubring E)

theorem k_val {a : E} (ha : IsFrobeniusPowerFixed p a) (h0 : a ≠ 0) : W.valuation a = 1 := by
  obtain ⟨n, hn, h⟩ := ha
  exact GeomSumConstantValues.val_const_one p W a h0 n hn h

theorem k_mem {a : E} (ha : IsFrobeniusPowerFixed p a) : a ∈ W := by
  by_cases h0 : a = 0
  · rw [h0]; exact W.zero_mem
  · rw [← W.valuation_le_one_iff, k_val W ha h0]

theorem k_eq {a b : E} (ha : IsFrobeniusPowerFixed p a) (hb : IsFrobeniusPowerFixed p b) (h : W.valuation (a - b) < 1) : a = b := by
  by_contra hne
  rw [k_val W (k_sub ha hb) (sub_ne_zero.2 hne)] at h
  exact lt_irrefl _ h

omit [Fact p.Prime] [CharP E p] in
theorem taylor2 (F : E[X]) (hc : ∀ k, F.coeff k ∈ W) {a b : E} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ t ∈ W, F.eval b = F.eval a + (derivative F).eval a * (b - a) + t * (b - a) ^ 2 := by
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts F).1 (RootReductionIntegrality.lift_of W F hc)
  let a' : W := ⟨a, ha⟩
  let d' : W := ⟨b - a, sub_mem hb ha⟩
  obtain ⟨t, ht⟩ := Polynomial.binomExpansion q a' d'
  refine ⟨(t : E), t.2, ?_⟩
  have e : ∀ z : W, F.eval (z : E) = ((q.eval z : W) : E) := by
    intro z; rw [← hq, Polynomial.eval_map]; exact Polynomial.eval₂_hom (algebraMap W E) z
  have e' : ∀ z : W, (derivative F).eval (z : E) = (((derivative q).eval z : W) : E) := by
    intro z; rw [← hq, Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.eval₂_hom (algebraMap W E) z
  have hb' : b = ((a' + d' : W) : E) := by simp [a', d']
  rw [hb', e, ht, e a', e' a']
  simp [a', d']

end ValuationTaylorExpansion
end G
end PadicSections

end
