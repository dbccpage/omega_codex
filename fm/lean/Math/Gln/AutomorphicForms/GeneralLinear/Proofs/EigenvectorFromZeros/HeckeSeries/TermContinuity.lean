import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.SecondSeriesBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem term_mul_eq_of_near (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (j : ℕ) (a κ : G k (m + 1))
    (hκ : Near Set.univ 0 X.M κ) (hv : gv X.v κ = 1) : tm X j (a * κ) = tm X j a := by
  obtain ⟨μ, -, -, -, h4⟩ := hP j
  simp only [tm, h4]
  congr 1
  refine Finsupp.sum_congr fun x _ => ?_
  congr 1
  have e : a * κ * uh (tt X) * uh (finitePlaceEmbedding X.v x) = a * uh (tt X) * uh (finitePlaceEmbedding X.v x) * κ := by
    rw [mul_assoc a κ, tt, commute_blockEmbed_finEmbed_of_localComponent_eq_one K.cmp K.mat X.v _ κ hv, mul_assoc a, mul_assoc _ κ, commute_blockEmbed_finEmbed_of_localComponent_eq_one K.cmp K.mat X.v _ κ hv]
    simp only [mul_assoc]
  rw [e, hB.lev κ _ hκ]

theorem term_mul_maximalCompact (K : AdelicBasicFacts) (X : Dat k m) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (j : ℕ) (a : G k (m + 1))
    (c : GL (Fin m) (X.v.adicCompletion k)) (hc : c ∈ KO X.v m) : tm X j (a * uh (finitePlaceEmbedding X.v c)) = tm X j a := by
  obtain ⟨μ, -, -, h3, -⟩ := hP j
  simp only [tm]
  congr 1
  have e : a * uh (finitePlaceEmbedding X.v c) * uh (tt X) = a * uh (tt X) * uh (finitePlaceEmbedding X.v c) := by
    rw [mul_assoc, mul_assoc, tt, ← map_mul, ← map_mul, ← map_mul, ← map_mul, scalar_mul_comm₃]
  rw [e, h3 c hc]

theorem red (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (j : ℕ) (a κ : G k (m + 1)) (ε : ℝ)
    (hκ : Near Set.univ ε X.M κ) (c : GL (Fin m) (X.v.adicCompletion k)) (hc : gv X.v κ = up m.le_succ c) :
    tm X j (a * κ) = tm X j (a * jE (glInfiniteComponent κ)) := by
  have hC := K.cmp k (m + 1)
  set κ' := (jE (glInfiniteComponent κ))⁻¹ * κ * (finitePlaceEmbedding X.v (gv X.v κ))⁻¹ with hκ'
  have e : a * κ = a * jE (glInfiniteComponent κ) * κ' * uh (finitePlaceEmbedding X.v c) := by
    rw [← jFU K.cmp K.mat, ← hc, hκ']
    group
  have g0 : glInfiniteComponent κ' = 1 := by
    rw [hκ', map_mul, map_mul, map_inv, map_inv, (hC.jE _).1, (hC.jF _ _).1]
    simp
  have gv_jFin_mul_self : gv X.v κ' = 1 := by
    rw [hκ', map_mul, map_mul, map_inv, map_inv, (hC.jE _).2, (hC.jF _ _).2.1]
    simp
  have gu : ∀ u, u ≠ X.v → gv u κ' = gv u κ := by
    intro u hu
    rw [hκ', map_mul, map_mul, map_inv, map_inv, (hC.jE _).2, (hC.jF _ _).2.2 u hu]
    simp
  have hN : Near Set.univ 0 X.M κ' := by
    refine ⟨by rw [g0]; simp, fun u hu => (hu trivial).elim, fun u => ?_⟩
    by_cases hu : u = X.v
    · subst hu
      rw [gv_jFin_mul_self]
      exact ⟨one_mem _, fun a b => by simp⟩
    · rw [gu u hu]
      exact hκ.2.2 u
  have hcK : c ∈ KO X.v m := mem_integralGroup_of_embed_mem K.cmp K.mat X.v c (hc ▸ (hκ.2.2 X.v).1)
  rw [e, term_mul_maximalCompact K X C0 hP j _ c hcK, term_mul_eq_of_near K X hB C0 hP j _ κ' hN gv_jFin_mul_self]

theorem dec (K : AdelicBasicFacts) (S : Finset (Pl k)) (g1 : G k (m + 1)) (h : g1 ∈ SmallerGroupLocus S) :
    ∃ (h1 : G k m) (g₀ : G k (m + 1)), Ofs S g₀ ∧ glInfiniteComponent g₀ = 1 ∧ g1 = uh h1 * (jE (glInfiniteComponent g1) * g₀) := by
  have hC := K.cmp k (m + 1)
  obtain ⟨h1, e0, e1⟩ := (K.cmp k m).ex 1 (fun u => if hu : u ∈ S then (h u hu).choose else 1) (by
    rw [Filter.eventually_cofinite]
    refine S.finite_toSet.subset fun u hu => ?_
    by_contra hn
    apply hu
    have : u ∉ S := hn
    simp only [this, dite_false]
    exact one_mem _)
  refine ⟨h1, (jE (glInfiniteComponent g1))⁻¹ * (uh h1)⁻¹ * g1, fun u hu => ?_, ?_, by group⟩
  · rw [map_mul, map_mul, map_inv, map_inv, (hC.jE _).2, gvU K.mat, e1 u]
    simp only [hu, dite_true]
    rw [← (h u hu).choose_spec]
    simp
  · rw [map_mul, map_mul, map_inv, map_inv, (hC.jE _).1, giU K.mat, e0]
    simp

theorem continuous_series_term (X : Dat k m) (hB : X.Bas) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (j : ℕ) : Continuous (tm X j) := by
  obtain ⟨μ, -, -, -, h4⟩ := hP j
  obtain ⟨r, hΦ, -⟩ := hB.mg
  have : tm X j = fun g => X.α⁻¹ ^ j * ∑ x ∈ μ.support, μ x * X.Φ (g * uh (tt X) * uh (finitePlaceEmbedding X.v x)) := by
    funext g
    simp only [tm, h4, Finsupp.sum]
  rw [this]
  refine continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_const.mul (hΦ.comp ?_))
  exact (continuous_id.mul continuous_const).mul continuous_const

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
