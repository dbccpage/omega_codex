import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.FiniteProducts

open Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem FiniteSetEulerFactors.extra_split (ex : Multiset (Nat.Primes × ℂ × ℤ)) (h : ∀ e ∈ ex, ‖e.2.1‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (ex.map fun e => (1 - e.2.1 * ((e.1 : ℕ) : ℂ) ^ (-s)) ^ e.2.2).prod *
      fac (ex.bind fun e => Multiset.replicate (-e.2.2).toNat (e.1, e.2.1)) s =
      fac (ex.bind fun e => Multiset.replicate e.2.2.toNat (e.1, e.2.1)) s := by
  induction ex using Multiset.induction_on with
  | empty => simp [fac]
  | cons e t ih =>
    have hne := FiniteSetEulerFactors.factor_ne_zero e.1 (h e (Multiset.mem_cons_self _ _)) hs
    have one : ∀ k : ℕ, fac (Multiset.replicate k (e.1, e.2.1)) s = (1 - e.2.1 * ((e.1 : ℕ) : ℂ) ^ (-s)) ^ (k : ℤ) := fun k => by
      simp [fac]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind, Multiset.cons_bind, FiniteSetEulerFactors.fac_add, FiniteSetEulerFactors.fac_add,
      ← ih fun x hx => h x (Multiset.mem_cons_of_mem hx), one, one, mul_mul_mul_comm, ← zpow_add₀ hne]
    congr 2
    omega

theorem completionEulerProductEquation_holds : CompletionEulerProductEquation := by
  rintro β μ ⟨C⟩
  choose! P hP using C.euler
  refine ⟨P, ⟨C.extra.bind fun e => Multiset.replicate e.2.2.toNat (e.1, e.2.1),
    C.extra.bind fun e => Multiset.replicate (-e.2.2).toNat (e.1, e.2.1), C.poles, C.Q, C.η, C.Ξ, fun x hx => ?_, C.QPositive,
    C.entire, C.zeros, fun s => ?_, fun s hs => ?_⟩, fun s hs => (hP s hs).1⟩
  · rcases Multiset.mem_add.1 hx with hx | hx <;>
    · obtain ⟨e, he, hx⟩ := Multiset.mem_bind.1 hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact C.le e he
  · rw [C.equation s, st, map_sub, map_one]
  · rw [(hP s hs).2, ← FiniteSetEulerFactors.extra_split C.extra C.le (one_pos.trans hs)]
    ring

end GeneralLinearForms.LanglandsGroupStatements
