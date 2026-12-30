import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.TateSeriesStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.MultiIndices

open Filter Topology

namespace PadicSections
namespace Y

theorem powerSeries_isTateSeries_on_polydisc : PowerSeriesIsTateSeriesOnPolydisc := by
  intro q _ h z p e r ε hz hε hεr
  let b : (Σ n : ℕ, (Fin n → Fin h)) → ℂ_[q] := fun x => p x.1 (fun k => Pi.single (x.2 k) 1)
  have hb : ∀ x, ‖b x‖ ≤ ‖p x.1‖ := by
    intro x
    refine ((p x.1).le_opNorm _).trans (le_of_eq ?_)
    simp [Pi.norm_single]
  have hF : ∀ α : Fin h →₀ ℕ, Finite {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α} := by
    intro α
    have hs : {x : Σ n : ℕ, (Fin n → Fin h) | WordMultiIndex x = α}.Finite :=
      (finite_setOf_word_length_le h (α.sum fun _ n => n)).subset fun x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← hx]
        exact (wordMultiIndex_deg x).ge
    exact hs.to_subtype
  let c : (Fin h →₀ ℕ) → ℂ_[q] := fun α =>
    ∑' x : {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α}, b x.1
  have hc : ∀ α, ‖c α‖ ≤ ‖p (α.sum fun _ n => n)‖ := by
    intro α
    have := hF α
    have := Fintype.ofFinite {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α}
    show ‖∑' x : {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α}, b x.1‖ ≤ _
    rw [tsum_fintype]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun x _ => ?_
    have e1 : (α.sum fun _ n => n) = x.1.1 := by
      have := wordMultiIndex_deg x.1
      rw [x.2] at this
      exact this
    rw [e1]
    exact hb x.1
  have ha : Tendsto (fun n : ℕ => ‖p n‖ * ε ^ n) atTop (𝓝 0) := by
    have h1 : ((Real.toNNReal ε : NNReal) : ENNReal) < p.radius := lt_of_lt_of_le hεr hz.r_le
    simpa [Real.coe_toNNReal _ hε.le] using (p.summable_norm_mul_pow h1).tendsto_atTop_zero
  have hdeg : Tendsto (fun α : Fin h →₀ ℕ => α.sum fun _ n => n) cofinite atTop := by
    refine tendsto_atTop.2 fun N => eventually_cofinite.2 ?_
    exact (finite_multiIndex_degree_le h N).subset fun α hα => by
      simp only [Set.mem_ofPred_eq, not_le] at hα ⊢
      omega
  have hlen : Tendsto (fun x : Σ n : ℕ, (Fin n → Fin h) => x.1) cofinite atTop := by
    refine tendsto_atTop.2 fun N => eventually_cofinite.2 ?_
    exact (finite_setOf_word_length_le h N).subset fun x hx => by
      simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
      omega
  refine ⟨c, ?_, ?_⟩
  · refine squeeze_zero (fun α => mul_nonneg (norm_nonneg _) (pow_nonneg hε.le _))
      (fun α => ?_) (ha.comp hdeg)
    exact mul_le_mul_of_nonneg_right (hc α) (pow_nonneg hε.le _)
  · intro om hom
    let y : Fin h → ℂ_[q] := fun k => om k - e k
    have hy : ‖y‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 hom
    have hyb : y ∈ Metric.eball (0 : Fin h → ℂ_[q]) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hy) hεr
    have h1 := hz.hasSum hyb
    have hey : e + y = om := by funext k; simp [y]
    rw [hey] at h1
    let t : (Σ n : ℕ, (Fin n → Fin h)) → ℂ_[q] := fun x => b x * ∏ k, y (x.2 k)
    have ht : ∀ x, ‖t x‖ ≤ ‖p x.1‖ * ε ^ x.1 := by
      intro x
      simp only [t, norm_mul, norm_prod]
      refine mul_le_mul (hb x) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
      calc ∏ k, ‖y (x.2 k)‖ ≤ ∏ _k : Fin x.1, ε :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => (norm_le_pi_norm y _).trans hy
        _ = ε ^ x.1 := by simp
    have hts : Summable t := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) ht (ha.comp hlen)
    have hS := hts.hasSum
    have h2 : HasSum (fun n => p n fun _ => y) (∑' x, t x) := by
      refine hS.sigma (g := fun n => p n fun _ => y) fun n => ?_
      convert hasSum_fintype (fun r : Fin n → Fin h => t ⟨n, r⟩) using 1
      exact multilinear_apply_diag_eq_sum_single (p n) y
    rw [h2.unique h1] at hS
    have h3 := (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv WordMultiIndex)).2 hS
    refine h3.sigma fun α => ?_
    have := hF α
    have := Fintype.ofFinite {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α}
    have h4 := (hasSum_fintype fun x : {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α} =>
      b x.1).mul_right (∏ k, (om k - e k) ^ α k)
    have e3 : c α = ∑ x : {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α}, b x.1 :=
      tsum_fintype _
    rw [e3]
    have e4 : ∀ x : {x : Σ n : ℕ, (Fin n → Fin h) // WordMultiIndex x = α},
        (t ∘ ⇑(Equiv.sigmaFiberEquiv WordMultiIndex)) ⟨α, x⟩ = b x.1 * ∏ k, (om k - e k) ^ α k := by
      intro x
      show b x.1 * ∏ k, y (x.1.2 k) = _
      rw [prod_eq_prod_pow_wordMultiIndex x.1 y, x.2]
    simp only [e4]
    exact h4

end Y
end PadicSections
