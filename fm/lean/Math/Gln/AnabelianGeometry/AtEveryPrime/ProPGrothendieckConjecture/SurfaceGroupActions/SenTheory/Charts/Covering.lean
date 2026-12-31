import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.Covering
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem cv_of_ev_cy_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CyclotomicTowerNormsAtEveryPrime → ChartCoverExistsAtEveryPrime := by
  intro _ cy p _ X p2 t B ht f
  have p1 : 1 < p := (Fact.out : p.Prime).one_lt
  have q1 : (1 : ℝ) < p := by exact_mod_cast p1
  obtain ⟨n, U, u, v, M, hM⟩ := exists_finite_chartCover_compl (P := {ϖ | ∃ a, 1 ≤ a ∧ (ϖ = 0 ∨ ϖ = X.ζ a - 1)}) f ⟨1, le_rfl, .inl rfl⟩ fun S s => by
    obtain ⟨l, r, ⟨l1, r1⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 s
    have l2 : max l 0 < 1 := max_lt l1 one_pos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans q1)) l2
    have e := (cy p X p2 (k + 1) (Nat.le_add_left 1 k)).1
    have lt : ‖X.ζ (k + 1) - 1‖ < 1 := not_le.1 fun g => (inv_lt_one_of_one_lt₀ q1).not_ge (e ▸ one_le_pow₀ g)
    refine ⟨_, ⟨k + 1, Nat.le_add_left 1 k, .inr rfl⟩, h ⟨(le_max_left l 0).trans_lt (not_le.1 fun g => hk.not_ge ?_), lt.trans r1⟩, lt⟩
    rw [← e]
    exact (pow_le_pow_of_le_one (norm_nonneg _) lt.le ((Nat.lt_pow_self p1).le.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt p1)))).trans (pow_le_pow_left₀ (norm_nonneg _) g k)
  choose c a b using fun i => exists_chart_over_affine_or_inverse ht (u i)
  refine ⟨n, c, f, a, ht, ?_, M, fun i j ne V m => ?_⟩
  · ext V; simp [b, ← v, mem_PP_iff₂]
  · rw [b, b] at m; exact hM i j ne _ ⟨m.1.2.2, m.2.2.2⟩

end ProPGrothendieck.SenTheoryCharts
