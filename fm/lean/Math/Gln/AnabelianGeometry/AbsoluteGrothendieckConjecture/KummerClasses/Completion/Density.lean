import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DecompositionGroup

namespace AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion
open Polynomial
variable {q : ℕ} [Fact q.Prime]

theorem mem_range {R k : Type} [Field R] [Field k] [IsAlgClosed k] [Algebra R k] [Algebra R ℂ_[q]]
    (j : k →+* ℂ_[q]) (hj : ∀ r : R, j (algebraMap R k r) = algebraMap R ℂ_[q] r) {x : ℂ_[q]}
    (hx : IsAlgebraic R x) : ∃ c : k, j c = x := by
  obtain ⟨p, hp, h⟩ := hx
  refine (IsAlgClosed.splits (p.map (algebraMap R k))).mem_range_of_isRoot (Polynomial.map_ne_zero hp) ?_
  have e : j.comp (algebraMap R k) = algebraMap R ℂ_[q] := RingHom.ext hj
  rw [IsRoot, Polynomial.map_map, eval_map, e]
  exact h

theorem approx {a : ℂ_[q]} (ha : IsAlgebraic ℚ_[q] a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℂ_[q], IsAlgebraic ℚ b ∧ ‖a - b‖ < δ := by
  have hm := minpoly.monic ha.isIntegral
  have hn : (minpoly ℚ_[q] a).natDegree ≠ 0 := (minpoly.natDegree_pos ha.isIntegral).ne'
  have hM : (0 : ℝ) < max ‖a‖ 1 := lt_max_of_lt_right one_pos
  have hd : DenseRange (algebraMap ℚ ℚ_[q]) := Padic.denseRange_ratCast q
  have hε : 0 < (δ / max ‖a‖ 1) ^ (minpoly ℚ_[q] a).natDegree / (((minpoly ℚ_[q] a).natDegree : ℝ) + 1) := by
    positivity
  obtain ⟨g, hg, hdeg, hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hm hε
  obtain ⟨b, hb, hlt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (L := ℂ_[q]) hε (minpoly.aeval ℚ_[q] a)
    hm (hg.map (algebraMap ℚ ℚ_[q])) (by rw [hg.natDegree_map, hdeg]) hc (IsAlgClosed.splits _)
  refine ⟨b, ⟨g, hg.ne_zero, ?_⟩, ?_⟩
  · have := (mem_aroots.1 hb).2
    rwa [aeval_map_algebraMap] at this
  · rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn,
      div_mul_cancel₀ _ hM.ne'] at hlt
    exact hlt

theorem alg_coe (y : PadicAlgCl q) : IsAlgebraic ℚ_[q] (y : ℂ_[q]) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[q]) y).algebraMap

theorem dense {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (j : k →+* ℂ_[q]) : DenseRange j := by
  refine Metric.denseRange_iff.2 fun (x : ℂ_[q]) (δ : ℝ) (hδ : 0 < δ) => ?_
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl q)) x _ hδ
  obtain ⟨b, hb, hlt⟩ := approx (alg_coe y) hδ
  obtain ⟨c, rfl⟩ := mem_range j (fun r : ℚ => by simp) hb
  refine ⟨c, (IsUltrametricDist.dist_triangle_max x y (j c)).trans_lt (max_lt hy ?_)⟩
  rwa [dist_eq_norm]

end AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion
