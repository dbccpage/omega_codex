import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ColumnInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (act_sum supp_sum)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (mul_localEmbed_mem_centreMirabolicSet adelicBlockEmbed_localEmbed uni_col centreMirabolic_of_unipotent)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq act_cont avg_sum co_cont)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def dm {H : Type} [Group H] (t : H) : H →₀ ℂ :=
  ∑ i : Bool, Finsupp.single (cond i t 1) (cond i 1 (-1))

theorem act_difference_apply {H : Type} [Group H] (t : H) (F : H → ℂ) (g : H) : act (dm t) F g = F (g * t) - F g := by
  rw [dm, act_sum, Fintype.sum_bool]
  simp [sub_eq_add_neg]

theorem eq_or_eq_one_of_mem_support_difference {H : Type} [Group H] {t y : H} (h : y ∈ (dm t).support) : y = t ∨ y = 1 := by
  obtain ⟨i, _, rfl⟩ := supp_sum _ _ _ h
  cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → LocalIwasawaMirabolicDecomposition → St_uniq → LocalTranslateSumLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → FixedByMirabolicCongruenceSubgroup := by
  intro K hC hw huq hlT hL k _ _ _ _ m S v ϖ M c α Φ W κ hκ g
  have C := K.cmp k (m + 1 + 1)
  have hK : ∀ κ ∈ KO v (m + 1), ∀ g, Φ (g * finitePlaceEmbedding v (up (m + 1).le_succ κ)) = Φ g := fun κ hκ g => by
    rw [← adelicBlockEmbed_localEmbed K.cmp]; exact W.kH κ hκ g
  have h0 : ∀ y ∈ CentreMirabolicLocus S, gv v y = 1 → ∀ l, ¬ (0 ≤ l) → co c 0 Φ (y * pw v ϖ l) = 0 := fun y hy hy1 l hl => by
    rw [W.h3 y hy hy1 l, firstCoordPowerSequence, if_neg (fun h => hl h.1), zero_mul]
  have colinv : ∀ β : Fin (m + 1) → v.adicCompletion k, (∀ i, ‖β i‖ ≤ 1) → ∀ g,
      Φ (g * finitePlaceEmbedding v (col (m + 1) β)) = Φ g := by
    intro β hβ g
    have mem : ∀ y ∈ (dm (finitePlaceEmbedding v (col (m + 1) β) : G k (m + 1 + 1))).support, ∀ g ∈ CentreMirabolicLocus S, g * y ∈ CentreMirabolicLocus S :=
      fun y hy g hg => by
        rcases eq_or_eq_one_of_mem_support_difference hy with rfl | rfl
        · exact mul_localEmbed_mem_centreMirabolicSet K.cmp hg (centreMirabolic_of_unipotent (uni_col K.mat _ _))
        · rwa [mul_one]
    obtain ⟨M₃, m1, _, m3⟩ := hlT k (m + 1 + 1) S v M (dm (finitePlaceEmbedding v (col (m + 1) β))) W.mem W.md fun y hy => by
      rcases eq_or_eq_one_of_mem_support_difference hy with rfl | rfl
      · exact ⟨(C.jF v _).1, fun u hu => (C.jF v _).2.2 u (by simpa using hu)⟩
      · exact ⟨map_one _, fun u _ => map_one _⟩
    have := huq k (m + 1) S M₃ c (act (dm (finitePlaceEmbedding v (col (m + 1) β))) Φ) W.un.1 m1 (act_cont _ W.cont)
      (fun γ g hγ => by rw [act_difference_apply, act_difference_apply, mul_assoc, W.inv γ _ hγ, W.inv γ _ hγ]) (m3 Φ W.lev)
      (by
        intro p hp0 hpm g hg
        rw [hL k (m + 1 + 1) c p _ Φ W.cont]
        refine (avg_sum K.avg _ _ (fun y x => co c p Φ (col p x * g * y)) fun y _ =>
          (co_cont K.psi K.avg c p W.cont).comp
            (((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const).mul continuous_const)).trans ?_
        refine Finset.sum_eq_zero fun y hy => ?_
        have := W.z00 p hp0 hpm (g * y) (mem y hy g hg)
        simp only [mul_assoc]
        rw [this, mul_zero])
      (fun g hg => by
        rw [hL k (m + 1 + 1) c 0 _ Φ W.cont, act_difference_apply,
          whittakerCoefficient_mul_integral_column_eq K hC hw hL (Nat.succ_pos m) W.unif W.mem W.cont W.inv hK W.cen W.un h0 hβ g hg, sub_self])
    have e := congrFun this g
    rw [act_difference_apply] at e
    exact sub_eq_zero.1 e
  obtain ⟨b, a, L, hb, ha, hL', hLM, rfl⟩ := k1_dec K W.deep hκ
  have near : Near Set.univ 0 M (finitePlaceEmbedding v L : G k (m + 1 + 1)) := by
    refine ⟨by rw [(C.jF v L).1]; simp, fun u hu => absurd trivial hu, fun u => ?_⟩
    by_cases e : u = v
    · subst e; rw [(C.jF u L).2.1]; exact ⟨hL', hLM⟩
    · rw [(C.jF v L).2.2 u e]; exact ⟨one_mem _, fun i j => by simp⟩
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, W.lev _ _ near, hK a ha, colinv b hb]

end GeneralLinearForms.Proofs₂.LevelInvariance
