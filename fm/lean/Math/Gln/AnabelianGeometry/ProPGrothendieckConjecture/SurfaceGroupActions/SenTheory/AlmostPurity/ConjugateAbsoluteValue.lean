import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
def conjugateAbsoluteValue {F N : Type} [Field F] [Field N] [Algebra F N] (w : Valuation N NNReal) (s : N ≃ₐ[F] N) : AbsoluteValue N ℝ where
  toFun y := w (s y)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h := w.map_add (s a) (s b)
    have : w (s (a + b)) ≤ w (s a) + w (s b) := by
      rw [map_add]; exact h.trans (max_le le_self_add le_add_self)
    exact_mod_cast this

theorem conjugateAbsoluteValue_apply {F N : Type} [Field F] [Field N] [Algebra F N] (w : Valuation N NNReal) (s : N ≃ₐ[F] N) (y : N) : conjugateAbsoluteValue w s y = w (s y) := rfl

theorem tameCover_conjugateAbs : GAa := by
  classical
  intro F N _ _ _ _ _ _ w x ⟨a, ha⟩ hx ε hε
  have ha' : (1 : ℝ) < w (algebraMap F N a) := by exact_mod_cast ha
  let v : Set.range (conjugateAbsoluteValue (F := F) w) → AbsoluteValue N ℝ := Subtype.val
  have hva : ∀ i, v i (algebraMap F N a) = w (algebraMap F N a) := by
    rintro ⟨_, s, rfl⟩
    show conjugateAbsoluteValue w s _ = _
    rw [conjugateAbsoluteValue_apply, s.commutes]
  have h1 : ∀ i, (v i).IsNontrivial := fun i => ⟨algebraMap F N a, fun h => by
    rw [h] at ha; simp at ha, by rw [hva]; exact ha'.ne'⟩
  have h2 : Pairwise fun i j => ¬ (v i).IsEquiv (v j) := by
    intro i j hij h
    obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 h
    have h3 := congrFun hc (algebraMap F N a)
    simp only [hva] at h3
    have c1 : c = 1 := by
      have := (Real.rpow_right_inj (y := c) (z := 1) (lt_trans one_pos ha') ha'.ne').1 (by rw [h3, Real.rpow_one])
      exact this
    refine hij (Subtype.ext (AbsoluteValue.ext fun y => ?_))
    have := congrFun hc y
    simpa [c1] using this
  let D : Finset (N ≃ₐ[F] N) := Finset.univ.filter fun s => conjugateAbsoluteValue w s = conjugateAbsoluteValue (F := F) w 1
  have hD : (D.card : N) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨1, by simp [D]⟩).ne'
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 (AbsoluteValue.denseRange_algebraMap_pi h1 h2)
    (fun i => WithAbs.toAbs (v i) (if i.1 = conjugateAbsoluteValue (F := F) w 1 then x / D.card else 0)) ε (by exact_mod_cast hε)
  have hs : ∀ s : N ≃ₐ[F] N, w ((if s ∈ D then x / D.card else 0) - s u) < ε := by
    intro s
    have h3 := (dist_le_pi_dist _ _ (⟨_, s, rfl⟩ : Set.range (conjugateAbsoluteValue (F := F) w))).trans_lt hu
    rw [dist_eq_norm] at h3
    have h4 : conjugateAbsoluteValue w s ((if conjugateAbsoluteValue w s = conjugateAbsoluteValue (F := F) w 1 then x / D.card else 0) - u) < ε := h3
    rw [conjugateAbsoluteValue_apply] at h4
    have h5 : s ((if conjugateAbsoluteValue w s = conjugateAbsoluteValue (F := F) w 1 then x / D.card else 0) - u) = (if s ∈ D then x / D.card else 0) - s u := by
      by_cases h : conjugateAbsoluteValue w s = conjugateAbsoluteValue (F := F) w 1
      · have : s x = x := hx s fun y => by
          have := DFunLike.congr_fun h y
          rw [conjugateAbsoluteValue_apply, conjugateAbsoluteValue_apply] at this
          exact_mod_cast this
        simp [D, h, this]
      · simp [D, h]
    rw [h5] at h4
    exact_mod_cast h4
  refine ⟨Algebra.trace F N u, ?_⟩
  have : x - algebraMap F N (Algebra.trace F N u) = ∑ s : N ≃ₐ[F] N, ((if s ∈ D then x / D.card else 0) - s u) := by
    rw [trace_eq_sum_automorphisms, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hD]
  rw [this]
  exact w.map_sum_lt hε.ne' fun s _ => hs s
end ProPGrothendieck.SenTheoryCharts
