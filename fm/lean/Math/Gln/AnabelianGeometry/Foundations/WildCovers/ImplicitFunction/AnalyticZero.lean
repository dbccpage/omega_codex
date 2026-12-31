import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.VectorSeries

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

variable {h : ℕ}

theorem hasFPowerSeriesOnBall_of_hasSum_scalars {ρ : ℝ} (hρ : 0 < ρ) {b : ℕ → ℂ_[q]}
    (hb : Tendsto (fun k => ‖b k‖ * ρ ^ k) atTop (𝓝 0)) {f : ℂ_[q] → ℂ_[q]} {t0 : ℂ_[q]}
    (hf : ∀ y : ℂ_[q], ‖y‖ < ρ → HasSum (fun k => b k * y ^ k) (f (t0 + y))) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ_[q] b) t0 (ENNReal.ofReal ρ) := by
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine ⟨?_, ENNReal.ofReal_pos.2 hρ, fun {y} hy => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hρ.le]
    exact hC ⟨n, rfl⟩
  · have hy' : ‖y‖ < ρ := by
      rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
      · exact hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hf y hy'

theorem hasFPowerSeriesOnBall_dotProduct_vectorSeries {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ)
    (om : Fin h → ℂ_[q]) :
    HasFPowerSeriesOnBall (fun t => om ⬝ᵥ L6_ev a t)
      (FormalMultilinearSeries.ofScalars ℂ_[q] fun k => om ⬝ᵥ ReexpandedVectorCoeff a t0 k) t0
      (ENNReal.ofReal ρ) := by
  refine hasFPowerSeriesOnBall_of_hasSum_scalars hρ (tendsto_norm_dotProduct_reexpandedVectorCoeff hρ ha ht0 om) fun y hy => ?_
  have ht : ‖t0 + y‖ ≤ ρ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht0 hy.le)
  simpa using hasSum_dotProduct_reexpandedVectorCoeff hρ ha ht0 ht om


theorem exists_analytic_zero_of_dotProduct {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ)
    (e : Fin h → ℂ_[q]) (he0 : e ⬝ᵥ L6_ev a t0 = 0) (he1 : e ⬝ᵥ ReexpandedVectorCoeff a t0 1 ≠ 0) :
    ∃ z : (Fin h → ℂ_[q]) → ℂ_[q], AnalyticAt ℂ_[q] z e ∧ z e = t0 ∧
      ∀ᶠ om in 𝓝 e, om ⬝ᵥ L6_ev a (z om) = 0 := by
  have hV : ∀ j, AnalyticAt ℂ_[q] (fun t => L6_ev a t j) t0 := by
    intro j
    have := (hasFPowerSeriesOnBall_dotProduct_vectorSeries hρ ha ht0 (Pi.single j 1)).analyticAt
    simpa [single_dotProduct] using this
  set g : (Fin h → ℂ_[q]) × ℂ_[q] → ℂ_[q] := fun p => p.1 ⬝ᵥ L6_ev a p.2 with hg
  have hga : AnalyticAt ℂ_[q] g (e, t0) := by
    have : g = fun p => ∑ j, p.1 j * L6_ev a p.2 j := rfl
    rw [this]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin h)), AnalyticAt ℂ_[q]
        (fun p : (Fin h → ℂ_[q]) × ℂ_[q] => p.1 j * L6_ev a p.2 j) (e, t0) := by
      intro j _
      have h1 : AnalyticAt ℂ_[q] (fun p : (Fin h → ℂ_[q]) × ℂ_[q] => p.1 j) (e, t0) :=
        ((ContinuousLinearMap.proj (R := ℂ_[q]) (φ := fun _ : Fin h => ℂ_[q]) j).comp
          (ContinuousLinearMap.fst ℂ_[q] (Fin h → ℂ_[q]) ℂ_[q])).analyticAt _
      have h2 : AnalyticAt ℂ_[q] (fun p : (Fin h → ℂ_[q]) × ℂ_[q] => L6_ev a p.2 j) (e, t0) :=
        (hV j).comp (analyticAt_snd (p := (e, t0)))
      exact h1.mul h2
    have := Finset.analyticAt_sum (𝕜 := ℂ_[q]) Finset.univ hterm
    convert this using 1
    funext p
    simp [Finset.sum_apply]
  set Φ : (Fin h → ℂ_[q]) × ℂ_[q] → (Fin h → ℂ_[q]) × ℂ_[q] := fun p => (p.1, g p) with hΦ
  have hΦa : AnalyticAt ℂ_[q] Φ (e, t0) := analyticAt_fst.prod hga
  set G' := fderiv ℂ_[q] g (e, t0) with hG'
  have hgd : HasFDerivAt g G' (e, t0) := hga.differentiableAt.hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ_[q] (Fin h → ℂ_[q]) ℂ_[q]).prod G' with hL
  have hΦd : HasFDerivAt Φ L (e, t0) := hasFDerivAt_fst.prodMk hgd
  have hG1 : G' (0, 1) = e ⬝ᵥ ReexpandedVectorCoeff a t0 1 := by
    have hd1 := ((hasFPowerSeriesOnBall_dotProduct_vectorSeries hρ ha ht0 e).hasFPowerSeriesAt.hasStrictDerivAt).hasDerivAt
    have hd2 : HasFDerivAt (fun t => g (e, t)) (G'.comp
        (ContinuousLinearMap.inr ℂ_[q] (Fin h → ℂ_[q]) ℂ_[q])) t0 :=
      hgd.comp t0 (hasFDerivAt_prodMk_right e t0)
    have := hd1.hasFDerivAt.unique hd2
    have h1 := congrArg (fun T : ℂ_[q] →L[ℂ_[q]] ℂ_[q] => T 1) this
    simp at h1
    exact h1.symm
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ huw
    simp only [hL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      Prod.mk_eq_zero] at huw
    obtain ⟨rfl, hw⟩ := huw
    have e1 : ((0 : Fin h → ℂ_[q]), w) = w • ((0 : Fin h → ℂ_[q]), (1 : ℂ_[q])) := by simp
    rw [e1, map_smul, hG1, smul_eq_mul] at hw
    simp [(mul_eq_zero.1 hw).resolve_right he1]
  let Le : ((Fin h → ℂ_[q]) × ℂ_[q]) ≃L[ℂ_[q]] ((Fin h → ℂ_[q]) × ℂ_[q]) :=
    (LinearEquiv.ofInjectiveEndo (L : ((Fin h → ℂ_[q]) × ℂ_[q]) →ₗ[ℂ_[q]] _) hLinj).toContinuousLinearEquiv
  have hLe : (Le : ((Fin h → ℂ_[q]) × ℂ_[q]) →L[ℂ_[q]] _) = L := by
    ext x <;> rfl
  have hfd : fderiv ℂ_[q] Φ (e, t0) = Le := by rw [hLe]; exact hΦd.fderiv
  have hstrict : HasStrictFDerivAt Φ (Le : ((Fin h → ℂ_[q]) × ℂ_[q]) →L[ℂ_[q]] _) (e, t0) := by
    rw [← hfd]; exact hΦa.hasStrictFDerivAt
  set R := hstrict.toOpenPartialHomeomorph Φ with hR
  have hRc : (R : _ → _) = Φ := hstrict.toOpenPartialHomeomorph_coe
  have hsrc : (e, t0) ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hΦe : Φ (e, t0) = (e, 0) := by simp [hΦ, hg, he0]
  have hsymm : AnalyticAt ℂ_[q] R.symm (e, 0) := by
    have := R.analyticAt_symm' (i := Le) hsrc (by rw [hRc]; exact hΦa) (by rw [hRc]; exact hfd)
    rwa [hRc, hΦe] at this
  have htgt : (e, (0 : ℂ_[q])) ∈ R.target := by
    rw [← hΦe, ← hRc]; exact R.map_source hsrc
  refine ⟨fun om => (R.symm (om, 0)).2, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ_[q] (fun om : Fin h → ℂ_[q] => (om, (0 : ℂ_[q]))) e :=
      analyticAt_id.prod analyticAt_const
    exact analyticAt_snd.comp (AnalyticAt.comp_of_eq hsymm h1 rfl)
  · have := R.left_inv hsrc
    rw [hRc, hΦe] at this
    simp [this]
  · have hcont : ContinuousAt (fun om : Fin h → ℂ_[q] => (om, (0 : ℂ_[q]))) e :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds (R.open_target.mem_nhds htgt)] with om hom
    have := R.right_inv hom
    rw [hRc] at this
    have h1 := congrArg Prod.fst this
    have h2 := congrArg Prod.snd this
    simp only [hΦ, hg] at h1 h2
    rw [h1] at h2
    exact h2

end Y
end PadicSections
