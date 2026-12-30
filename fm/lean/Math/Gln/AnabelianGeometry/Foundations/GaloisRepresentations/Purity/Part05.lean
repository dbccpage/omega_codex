import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CosetSums
noncomputable section
namespace PadicSections.G.PurityGeneralLinear
theorem purity_lemma_one_holds : BoundedSeparatedVectorsPacking := by
  intro X I _ v C h1 h2
  by_contra hI
  have : Infinite I := not_finite_iff_infinite.1 hI
  let e := Infinite.natEmbedding I
  let w : ℕ → EuclideanSpace ℂ X := fun n => WithLp.toLp 2 (v (e n))
  obtain ⟨a, -, φ, hφ, L⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ X)) (r := √C)) (x := w) fun n => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (h1 _)
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 L.cauchySeq 1 one_pos
  have := hn (n + 1) n.le_succ
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos, one_pow] at this
  refine this.not_ge ?_
  simp only [dist_eq_norm]
  exact h2 _ _ fun k => (hφ n.lt_succ_self).ne' (e.injective k)
end PadicSections.G.PurityGeneralLinear
