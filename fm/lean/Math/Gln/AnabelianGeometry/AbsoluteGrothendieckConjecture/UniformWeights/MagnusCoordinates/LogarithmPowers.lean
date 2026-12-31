import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem magnusCoord_one_eq_zero (hμ : IsMagnusSeries₂ p b μ) (w : List (Fin R)) (hw : w ≠ []) : μ 1 w = 0 := by
  have h := congrFun (magnusTruncation_one p hμ w.length) ⟨w, le_rfl⟩
  simp only [mu0, truncOne, hw, if_false] at h
  exact AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.padicIntToComplexPadic_injective₂ p (by rw [h]; simp)

theorem pow_short (hμ : IsMagnusSeries₂ p b μ) (z : V) (d : ℕ)
    (hlow : ∀ w : List (Fin R), w ≠ [] → w.length < d → μ z w = 0) :
    ∀ (k : ℕ) (w : List (Fin R)), w ≠ [] → w.length ≤ d → μ (z ^ k) w = k * μ z w := by
  intro k
  induction k with
  | zero => intro w hw _; rw [pow_zero, magnusCoord_one_eq_zero p hμ w hw]; simp
  | succ k ih =>
    intro w hw hwd
    rw [pow_succ, hμ.2.2.1, wordSeriesMul]
    obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 :=
      ⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ i ∈ Finset.range m, μ (z ^ k) (w.take (i + 1)) * μ z (w.drop (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hlow (w.drop (i + 1)) ?_ ?_, mul_zero]
      · intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      · simp only [List.length_drop]
        omega
    rw [hmid, zero_add, List.take_zero, hμ.2.1, one_mul, List.drop_zero,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), hμ.2.1 z, mul_one,
      ih w hw hwd]
    push_cast
    ring

end

section
variable {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {ρ : H →* MulAut V} {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem exists_magnus_coordinate_ne_zero (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) (z : V) (hz : z ≠ 1) :
    ∃ w : List (Fin R), w ≠ [] ∧ μ z w ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := z)).isOpen_compl (by simpa using hz.symm)
  have hzM : z ∉ M := fun h => hM h rfl
  have hMo : IsOpen (M.toSubgroup : Set V) := M.isOpen'
  haveI hMn : M.toSubgroup.Normal := M.isNormal'
  have hMc : IsClopen (M.toSubgroup : Set V) := ⟨Subgroup.isClosed_of_isOpen _ hMo, hMo⟩
  obtain ⟨e, he⟩ := hB.2.2.1 M.toSubgroup hMo hMn
  let f : V → ℤ_[p] := fun y => if y ∈ M.toSubgroup then 1 else 0
  have hfc : Continuous f := by
    refine continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
    have : frontier {x : V | x ∈ M.toSubgroup} = ∅ := hMc.frontier_eq
    rw [this] at ha
    exact absurd ha (Set.notMem_empty a)
  obtain ⟨C, hC, hnil⟩ := augmentationPowerInclusion₂ p V M.toSubgroup e 0 0 he
  have hdiv := hnil 0 M.toSubgroup (Fin.elim0 : Fin 0 → V) hMn le_rfl (fun i => i.elim0)
    le_sup_right (fun u hu v hv => by
      have := M.toSubgroup.mul_mem (M.toSubgroup.mul_mem (M.toSubgroup.mul_mem hu hv)
        (M.toSubgroup.inv_mem hu)) (M.toSubgroup.inv_mem hv)
      exact this) (fun v hv => by simpa using hv) f (by
      intro l hl hl1 y
      match l, hl1 with
      | [v], _ =>
        have hv : v ∈ M.toSubgroup := hl v (List.mem_singleton_self v)
        simp only [dif, mul_one, one_mul, f]
        by_cases hy : y ∈ M.toSubgroup
        · rw [if_pos (M.toSubgroup.mul_mem hv hy), if_pos hy, sub_self]
        · have : v * y ∉ M.toSubgroup := fun h => hy (by
            have := M.toSubgroup.mul_mem (M.toSubgroup.inv_mem hv) h
            rwa [inv_mul_cancel_left] at this)
          rw [if_neg this, if_neg hy, sub_self])
  have htend : Tendsto (fun w : List (Fin R) => dif (bw b w) f) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε hp1
    rw [Filter.eventually_cofinite]
    refine (List.finite_length_lt (Fin R) (a * C)).subset fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
    by_contra hlen
    push_neg at hlen
    have h1 := hdiv a (bw b w) (by simp only [bw, List.length_map, pow_zero, mul_one]; exact hlen)
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ a).2 (Ideal.mem_span_singleton.2 h1)
    have h3 : (p : ℝ) ^ (-(a : ℤ)) = (p : ℝ)⁻¹ ^ a := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [dist_zero_right] at hw
    linarith
  have hmag := (senBound_magnusExpansion_holds p V R b μ hB.2.2.1 hB.2.2.2.1 hμ f hfc htend).1
  have hsame : (fun w => μ z w * dif (bw b w) f) = fun w => μ 1 w * dif (bw b w) f := by
    funext w
    by_cases hw : w = []
    · rw [hw, hμ.2.1, hμ.2.1]
    · rw [hcon w hw, magnusCoord_one_eq_zero p hμ w hw]
  have h1 := hmag z
  rw [hsame] at h1
  have h2 := h1.unique (hmag 1)
  simp only [f, if_pos M.toSubgroup.one_mem] at h2
  split_ifs at h2 with hh
  · exact hzM hh
  · exact zero_ne_one h2

end
end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
