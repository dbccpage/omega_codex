import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.VanishingLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]

theorem vanish (P : Par N) (T : ℕ → Finset (GL (Fin N) K × (NormalClosureIntegers K)[X])) (c : ℕ → GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p])
    (cau : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ b, IsForm K b → ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
      ‖∑ t ∈ T n, b (c n t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1) - ∑ t ∈ T m, b (c m t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε)
    (cls : ∀ (w : ℕ) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ω.w = w → ∀ x ∈ iwahoriSubgroup₈ K N, ω.y = mats x.val →
      Tendsto (fun n => ∑ t ∈ T n, c n t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ b, IsForm K b → ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
      ‖∑ t ∈ T n, b (c n t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε := by
  intro ε pos
  obtain ⟨n₀, h₀⟩ := cau ε pos
  refine ⟨n₀, fun n hn b hb f ω => ?_⟩
  let G (m : ℕ) (ω : AffinoidPoint K N) : ℂ_[p] := ∑ t ∈ T m, b (c m t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)
  have cs (ω : AffinoidPoint K N) : CauchySeq (fun m => G m ω) := Metric.cauchySeq_iff.2 fun δ hδ => by
    obtain ⟨m₀, h⟩ := cau (δ / 2) (half_pos hδ)
    exact ⟨m₀, fun m hm m' hm' => (dist_eq_norm (G m ω) (G m' ω)).trans_lt ((h m hm m' hm' b hb f ω).trans_lt (half_lt_self hδ))⟩
  choose F hF using fun ω => cauchySeq_tendsto_of_complete (cs ω)
  have F0 := lim_zero P f F T (fun m t => b (c m t)) (fun m t => hb.1 _) (fun δ hδ => by
    obtain ⟨m₀, h⟩ := cau δ hδ
    exact ⟨m₀, fun ω => le_of_tendsto ((hF ω).sub_const (G m₀ ω)).norm
      (eventually_atTop.2 ⟨m₀, fun m hm => h m hm m₀ le_rfl b hb f ω⟩)⟩) (fun w ω x mx hw hy => by
    obtain rfl : ω = (BoundaryVector.om w).mul x := AffinoidPoint.ext (by simpa using hw) (by rw [hy, BoundaryVector.om_mul_y_eq_mats mx])
    have val (t : GL (Fin N) K × (NormalClosureIntegers K)[X]) :
        Polynomial.aeval ((BoundaryVector.om w : AffinoidPoint K N).mul x).w t.2 * P.coef f ((BoundaryVector.om w).mul x) t.1 ∈ CritCl.NormalClosureCoefficientField K := by
      rw [hw, BoundaryVector.aeval_nat]
      refine mul_mem (CritCl.algebraMap_normalClosureIntegers_mem _) ?_
      unfold Par.coef Par.cut; split_ifs with m
      · rw [algHom_apply, AffinoidPoint.mul_mul _ (iwahori_le_monoid m) (iwahori_le_monoid mx)]
        exact mul_mem (prod_mem fun σ _ => zpow_mem (CritCl.emb_mem ..) _) (BoundaryVector.apply_mem (mul_mem m mx) f)
      · simp
    have e (m : ℕ) : G m ((BoundaryVector.om w).mul x) = b (∑ t ∈ T m, c m t *
        (Polynomial.aeval ((BoundaryVector.om w : AffinoidPoint K N).mul x).w t.2 * P.coef f ((BoundaryVector.om w).mul x) t.1)) := by
      refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' b hb.2.1) _ _).symm
      refine Finset.sum_congr rfl fun t _ => ?_
      show _ = b _
      rw [mul_comm (c m t), hb.2.2.1 _ (val t), mul_comm]
    refine tendsto_nhds_unique (hF _) (squeeze_zero_norm (fun m => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (cls w f _ hw x mx hy)))
    rw [e]; exact hb.2.2.2 _)
  simpa [F0 ω, G] using le_of_tendsto ((hF ω).const_sub (G n ω)).norm (eventually_atTop.2 ⟨n₀, fun m hm => h₀ n hn m hm b hb f ω⟩)

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
