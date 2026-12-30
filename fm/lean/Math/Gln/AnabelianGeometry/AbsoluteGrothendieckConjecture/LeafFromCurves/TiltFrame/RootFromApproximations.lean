import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Mathlib.Analysis.Normed.Field.Dense

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open Polynomial Filter Topology

noncomputable section

theorem ac_root_of_approx {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]
    [CompleteSpace E] (P : E[X]) (hm : P.Monic) (hd : P.natDegree ≠ 0)
    (hap : ∀ ε : ℝ, 0 < ε → ∃ z : E, ‖z‖ ≤ 1 ∧ ‖P.eval z‖ < ε) : ∃ e : E, P.eval e = 0 := by
  classical
  let F := P.SplittingField
  let : NormedField F := spectralNorm.normedField E F
  let : NormedAlgebra E F := spectralNorm.normedAlgebra E F
  have hspl : (P.map (algebraMap E F)).Splits := SplittingField.splits P
  have hdeg0 : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  have key : ∀ n : ℕ, ∃ z : E, ∃ b ∈ P.aroots F,
      ‖algebraMap E F z - b‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    set ε : ℝ := δ ^ P.natDegree / ((P.natDegree : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨z, hz1, hz⟩ := hap ε hε0
    have hfm : (P - C (P.eval z)).Monic :=
      hm.sub_of_left (lt_of_le_of_lt degree_C_le hdeg0)
    have hfd : (P - C (P.eval z)).natDegree = P.natDegree := natDegree_sub_C
    have ha : (P - C (P.eval z)).aeval (algebraMap E F z) = 0 := by
      rw [aeval_algebraMap_apply_eq_algebraMap_eval]
      simp
    have hco : ∀ i : ℕ, ‖P.coeff i - (P - C (P.eval z)).coeff i‖ < ε := by
      intro i
      rw [coeff_sub, sub_sub_cancel, coeff_C]
      split_ifs
      · exact hz
      · simpa using hε0
    obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε0 ha hfm hm
      hfd.symm hco hspl
    refine ⟨z, b, hb, lt_of_lt_of_le hab (le_of_eq ?_)⟩
    rw [hfd, norm_algebraMap', max_eq_right hz1, mul_one, hε, mul_div_cancel₀ _ (by positivity)]
    exact Real.pow_rpow_inv_natCast hδ0.le hd
  choose z b hb hzb using key
  obtain ⟨c, hcT, hfreq⟩ : ∃ c ∈ (P.aroots F).toFinset, ∃ᶠ n in atTop, b n = c := by
    by_contra hno
    simp only [not_exists, not_and, Filter.not_frequently] at hno
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 hno).exists
    exact hn (b n) (Multiset.mem_toFinset.2 (hb n)) rfl
  obtain ⟨φ, hφm, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have htend : Tendsto (fun k : ℕ => algebraMap E F (z (φ k))) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφm.tendsto_atTop)
    have := hzb (φ k)
    rw [hφ k] at this
    exact this.le
  have hiso : Isometry (algebraMap E F) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap E F) (fun x => norm_algebraMap' F x)
  have hcl : c ∈ closure (Set.range (algebraMap E F)) :=
    mem_closure_of_tendsto htend (Eventually.of_forall fun k => ⟨_, rfl⟩)
  rw [hiso.isClosedEmbedding.isClosed_range.closure_eq] at hcl
  obtain ⟨e, he⟩ := hcl
  refine ⟨e, (algebraMap E F).injective ?_⟩
  have hc := (mem_aroots.1 (Multiset.mem_toFinset.1 hcT)).2
  rw [← he, aeval_algebraMap_apply_eq_algebraMap_eval] at hc
  rw [hc, map_zero]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
