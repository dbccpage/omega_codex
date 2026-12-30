import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorShiftLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem eul_sum {ι : Type} (t : Finset ι) (a : ι → Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (∑ i ∈ t, a i) X = ∏ i ∈ t, eulerFactorPolynomial (a i) X := by
  induction t using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [eulerFactorPolynomial]

theorem u0 (hq : NumberFieldPlaces.St_q1) {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (b : Sys k) (n : ℕ) (hn : 0 < n) (hc : ∀ v ∉ S, (b v).card = n)
    (h0 : ∀ v ∉ S, ∀ z ∈ b v, z ≠ 0) (u : ℝ) (h : ∀ v ∉ S, b v = (b v).map (· * qs v (u * I))) : u = 0 := by
  have : (n : ℝ) * u = 0 := (hq k).2.2 S _ fun v hv => by
    have h1 := congrArg Multiset.prod (h v hv)
    rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hc v hv] at h1
    have h2 : (b v).prod ≠ 0 := fun h' => by
      obtain h3 := Multiset.prod_eq_zero_iff.1 h'
      exact h0 v hv 0 h3 rfl
    have h3 : qs v (u * I) ^ n = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
    rw [← h3]
    unfold qs
    rw [← cpow_nat_mul]; congr 1; push_cast; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

end GeneralLinearForms.Proofs₂.EulerFactorShiftLemmas
