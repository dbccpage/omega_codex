import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_mul
open GeneralLinearForms.SelbergMembership GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

lemma eq0_one : ClearedFunctionalEquation 0 0 fun _ => 1 := ⟨1, 0, 1, one_pos, rfl, by simp, one_ne_zero, fun s => by simp [ig]⟩

lemma eq0_mul {d d' m m' : ℕ} {G G' : ℂ → ℂ} (h : ClearedFunctionalEquation d m G) (h' : ClearedFunctionalEquation d' m' G') : ClearedFunctionalEquation (d + d') (m + m') (G * G') := by
  obtain ⟨N, μ, ε, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨N', μ', ε', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨N * N', μ + μ', ε * ε', mul_pos h1 h1', by rw [Multiset.card_add, h2, h2'],
    fun x hx => (Multiset.mem_add.1 hx).elim (h3 x) (h3' x), mul_ne_zero h4 h4', fun s => ?_⟩
  have ia : ∀ z, ig (μ + μ') z = ig μ z * ig μ' z := fun z => by simp [ig]
  have e := congrArg₂ (· * ·) (h5 s) (h5' s)
  simp only [ia, ofReal_mul, mul_cpow_ofReal_nonneg h1.le h1'.le, Pi.mul_apply, map_mul, pow_add]
  linear_combination e

lemma isSelbergEulerProduct_mul {k : Type} [Field k] [NumberField k] {d d' : ℕ} {β β' : Sys k} {F F' : ℂ → ℂ} (h : IsSelbergEulerProduct d β F) (h' : IsSelbergEulerProduct d' β' F') :
    IsSelbergEulerProduct (d + d') (fun v => β v + β' v) fun z => F z * F' z := by
  obtain ⟨⟨n, h1⟩, h2, h3, h4, m, G, h5, h6, h7⟩ := h
  obtain ⟨⟨n', h1'⟩, h2', h3', h4', m', G', h5', h6', h7'⟩ := h'
  refine ⟨⟨n + n', fun v => ?_⟩, fun v z hz => (Multiset.mem_add.1 hz).elim (h2 v z) (h2' v z), fun s hs => ?_,
    fun s hs h => mul_ne_zero (h4 s hs h) (h4' s hs h), m + m', G * G', FiniteOrderEntire.finiteOrder_mul _ _ h5 h5', fun s hs => ?_, eq0_mul h7 h7'⟩
  · rw [Multiset.card_add]; exact add_le_add (h1 v) (h1' v)
  · convert (h3 s hs).mul (h3' s hs) using 2
    simp [eulerFactorPolynomial, mul_comm]
  · rw [Pi.mul_apply, h6 s hs, h6' s hs]; ring

theorem main : SelbergMembership.St_mul := by
  intro k _ _ ι s d β F
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, Finset.prod_empty]
    refine ⟨⟨0, fun v => by simp⟩, by simp, fun s _ => ?_, by simp, 0, fun _ => 1, FiniteOrderEntire.finiteOrder_const 1, by simp, eq0_one⟩
    simpa [eulerFactorPolynomial] using hasProd_one
  | insert i s hi ih =>
    intro h
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact isSelbergEulerProduct_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end GeneralLinearForms.Proofs₂.SelbergMembership_mul
