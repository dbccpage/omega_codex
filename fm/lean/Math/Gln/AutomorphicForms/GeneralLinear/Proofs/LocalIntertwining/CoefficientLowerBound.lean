import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.LocalPairSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.CoefficientBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Components
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaurentCoefficientVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSizeInequality

theorem cmp : AdelicAnalysis.St_cmp := GeneralLinearForms.Proofs₂.AdelicGroupComponents.main (GeneralLinearForms.Proofs₂.AdeleNormBasics.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main)

theorem lc_van (hU : UniformWhittakerSupportBound) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) (ϖ : (u.adicCompletion k)ˣ) (t : u.adicCompletion k)
    (hc0 : c ≠ 0) (hϖ : Unif u ϖ) (ht : t ≠ 0) : ∃ C : ℤ, ∀ (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (f' : GL (Fin m) (u.adicCompletion k) → ℂ),
    IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w → ∀ j < C, Lc u ϖ (fun h => w (up m.le_succ h) * f' h * 1) j = 0 := by
  have hc := cmp
  have hm := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  obtain ⟨C, hC⟩ := hU k u (m + 1) c ϖ t hc0 hϖ ht
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = m * C.toNat := ⟨_, rfl⟩
  refine ⟨-((m * D : ℕ) : ℤ), fun w f' W1 S1 j hj => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : GL (Fin m) (u.adicCompletion k) → ℂ, f = fun h => w (up m.le_succ h) * f' h * 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin m → ℤ) → ℂ, T = fun l => (q u : ℂ) ^ twoRhoPairing l * mK u fun κ => f (dg (fun j => ϖ ^ l j) * κ) := ⟨_, rfl⟩
  have hLc : ∀ j, Lc u ϖ f j = ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1 := by intro j; rw [hT]; rfl
  have supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i := by
    intro l hl i
    have : ∃ κ ∈ KO u m, f (dg (fun j => ϖ ^ l j) * κ) ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hl
      rw [hT]
      show _ * mK u (fun κ => f (dg (fun j => ϖ ^ l j) * κ)) = 0
      rw [compactMean_eq_zero hc u hn, mul_zero]
    obtain ⟨κ, hκ, hfk⟩ := this
    have hw : w (dg (fun j => ϖ ^ ex l j) * up m.le_succ κ) ≠ 0 := by
      intro e
      apply hfk
      rw [hf]
      show w (up m.le_succ (dg (fun j => ϖ ^ l j) * κ)) * _ * 1 = 0
      rw [map_mul, upperLeftEmbedding_diagonal_zpow hm, e]; simp
    have h1 := exponent_lower_bound m C.toNat (ex l) (by unfold ex; simp)
      (fun i j hij => (neg_le_neg (Int.self_le_toNat C)).trans (hC w W1 S1 (ex l) _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) hw i j hij)) i.castSucc
    have h2 : ex l i.castSucc = l i := by unfold ex; simp
    rw [h2, ← hD] at h1
    exact h1
  rw [← hf, hLc]
  refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
  by_contra hl
  have := neg_mul_le_sum_of_neg_le D l.1 (supp l.1 hl)
  rw [l.2] at this
  linarith

end GeneralLinearForms.Proofs₂.LaurentCoefficientVanishing
