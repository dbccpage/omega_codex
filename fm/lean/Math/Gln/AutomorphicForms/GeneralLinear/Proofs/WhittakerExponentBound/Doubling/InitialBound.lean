import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingInitialBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem prod_le (a : Multiset ℂ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ z ∈ a, ‖z‖ ≤ r) : ‖a.prod‖ ≤ r ^ a.card := by
  induction a using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (h x (Multiset.mem_cons_self _ _)) (norm_nonneg _) (pow_nonneg hr _)

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_char → WhittakerExponentBound.SatakeModulusExponentNonneg := by
  intro hq hchar k _ _ f δ hb
  haveI : Infinite (Pl k) := (hq k).2.1
  obtain ⟨u, a, hS, hle⟩ := hb.exists
  obtain ⟨η, _, _, hη⟩ := (hchar k).1 f
  have h1 := (hη u a hS).2
  have hq2 := (hq k).1 u
  have hq0 : 0 < q u := by linarith
  by_contra hneg
  have hδ : δ < 0 := not_le.1 hneg
  have hlt : q u ^ δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hδ
  have h2 := prod_le a _ (Real.rpow_nonneg hq0.le δ) hle
  rw [h1, hS.1] at h2
  have h3 : (q u ^ δ) ^ f.n < 1 := pow_lt_one₀ (Real.rpow_nonneg hq0.le δ) hlt f.pos.ne'
  linarith

end GeneralLinearForms.Proofs₂.DoublingInitialBound
