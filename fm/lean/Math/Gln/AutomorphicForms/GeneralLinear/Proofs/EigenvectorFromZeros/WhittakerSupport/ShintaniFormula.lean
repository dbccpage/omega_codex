import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerShintaniFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory

theorem act_single {H : Type} [Group H] (y : H) (c : ℂ) (φ : H → ℂ) (g : H) : act (Finsupp.single y c) φ g = c * φ (g * y) := by
  unfold act; rw [Finsupp.sum_single_index (by simp)]

theorem act_add {H : Type} [Group H] (μ ν : H →₀ ℂ) (φ : H → ℂ) (g : H) : act (μ + ν) φ g = act μ φ g + act ν φ g := by
  unfold act; exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring

theorem act_sum {H ι : Type} [Group H] (t : Finset ι) (f : ι → H) (φ : H → ℂ) (g : H) :
    act (∑ h ∈ t, Finsupp.single (f h) 1) φ g = ∑ h ∈ t, φ (g * f h) := by
  induction t using Finset.induction_on with
  | empty => simp [act]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, act_add, ih, act_single, one_mul]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sat_co [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hL : GeneralLinearForms.RecurrencesAndSeparation.CoefficientTranslationLinearity) (c : k) (u : Pl k) {a : Multiset ℂ} {Θ : G k n → ℂ} (cΘ : Continuous Θ) (hS : Sat u Θ a) :
    Sat u (co c 0 Θ) a := by
  have A := K.co1 k n c
  refine ⟨hS.1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [← A.rt]; congr 1; exact funext fun z => hS.2.1 x hx z
  · have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin K.cos k u n i ϖ hϖ hi
    have he : ∀ φ : G k n → ℂ, hecke u (blockScalarDiagonal i ϖ) φ = act (∑ h ∈ hf.toFinset, Finsupp.single (finitePlaceEmbedding u h.out) 1) φ := fun φ => funext fun g => by
      rw [act_sum]; unfold hecke; rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    rw [he, ← hL k n c 0 _ Θ cΘ, ← he]
    have : hecke u (blockScalarDiagonal i ϖ) Θ = act (Finsupp.single 1 (√(q u) ^ (i * (n - i)) * a.esymm i)) Θ := funext fun g => by
      rw [act_single, mul_one]; exact hS.2.2 ϖ hϖ i hi g
    rw [this, hL k n c 0 _ Θ cΘ, act_single, mul_one]

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → GeneralLinearForms.RecurrencesAndSeparation.CoefficientTranslationLinearity → SymmetricFunctions.ShintaniFormula₂ → SymmetricFunctions.PieriFunctionUniqueness → GodementJacquet.PieriRecursionHasSolution → ShintaniWhittakerFormula := by
  intro K hC hL hsh huq hpie k _ _ _ n c u ϖ a Θ hUn hϖ cΘ iΘ hS h0
  have ha : a.prod ≠ 0 := Multiset.prod_ne_zero h0
  obtain ⟨s, hs, s0⟩ := hpie n a hS.1 ha
  obtain ⟨D, hD⟩ := K.dif k
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (K.psi k).2.2.2.1 0
    rwa [map_zero] at this
  refine ⟨s, hs, s0, fun y hy l => ?_⟩
  have hP := GeneralLinearForms.Proofs₂.MirabolicFactorization.loc ((K.q1 k).1 u) hsh (K.bas k) (K.cmp k n) (K.psi k).1 hp0 (co c 0 Θ) c D ϖ a hD hϖ ha (sat_co K hL c u cΘ hS)
    (fun y g hy => (hC k n c Θ n cΘ iΘ 0 (Nat.zero_le _)).2.2.1 y g (((K.mat (Ad k) n).z0 y).2.2.1.1 hy)) (fun _ => 1) y (fun i _ => by
      have : (rt (fun _ : Fin n => (1 : (Ad k)ˣ)) i) = 1 := by unfold rt; split_ifs <;> simp
      rw [this, Units.val_one, mul_one]
      exact hUn.2 D hD u (by simp)) (by rw [hy]; exact one_mem _)
  have d1 : (dg fun _ : Fin n => (1 : (Ad k)ˣ)) = 1 := GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_one₃
  have cm : ∀ x, finitePlaceEmbedding u x * y = y * finitePlaceEmbedding u x := fun x => by
    refine (K.cmp k n).ext _ _ (by rw [map_mul, map_mul, ((K.cmp k n).jF u x).1, one_mul, mul_one]) fun w => ?_
    rw [map_mul, map_mul]
    by_cases h : w = u
    · subst h; rw [hy, one_mul, mul_one]
    · rw [((K.cmp k n).jF u x).2.2 w h, one_mul, mul_one]
  simp only [d1, one_mul, cm] at hP
  have hz := huq n a _ (GeneralLinearForms.Proofs₂.MirabolicFactorization.pieri_lin hP hs 1 (-(co c 0 Θ y))) (by
    have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
      rw [← GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_one₃]; congr 1
    have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
    simp only [h0, hr, map_one, mul_one, zpow_zero, s0]; ring)
  have := congrFun hz l
  simp only [Pi.zero_apply] at this
  linear_combination this

end GeneralLinearForms.Proofs₂.WhittakerShintaniFormula
