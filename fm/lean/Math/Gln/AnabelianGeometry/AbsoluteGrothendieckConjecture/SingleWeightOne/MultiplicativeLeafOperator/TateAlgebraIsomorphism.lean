import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.MultiplicativeLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

def sequenceToTateSeries (c : ℂ_[p]) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    Fin R → MvPowerSeries (Fin g) ℂ_[p] :=
  fun i => (fun M : Fin g →₀ ℕ => v (i, M) * (c ^ M.degree)⁻¹ : MvPowerSeries (Fin g) ℂ_[p])

theorem finsupp_prod_pow_eq_pow_degree (r : ℝ) (M : Fin g →₀ ℕ) : M.prod (fun _ e => r ^ e) = r ^ M.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem sequenceToTateSeries_coeff (c : ℂ_[p]) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) (i : Fin R)
    (M : Fin g →₀ ℕ) : coeff M (sequenceToTateSeries c v i) = v (i, M) * (c ^ M.degree)⁻¹ := rfl

theorem sequenceToTateSeries_term (c : ℂ_[p]) (hc : c ≠ 0) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) (i : Fin R)
    (M : Fin g →₀ ℕ) :
    ‖coeff M (sequenceToTateSeries c v i)‖ * M.prod (fun _ e => ‖c‖ ^ e) = ‖v (i, M)‖ := by
  rw [sequenceToTateSeries_coeff, finsupp_prod_pow_eq_pow_degree, norm_mul, norm_inv, norm_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)), mul_one]

theorem sequenceToTateSeries_add (c : ℂ_[p]) (v w : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    sequenceToTateSeries c (v + w) = sequenceToTateSeries c v + sequenceToTateSeries c w := by
  funext i
  ext M
  show (v + w) (i, M) * (c ^ M.degree)⁻¹ = v (i, M) * (c ^ M.degree)⁻¹ + w (i, M) * (c ^ M.degree)⁻¹
  rw [Pi.add_apply, add_mul]

theorem sequenceToTateSeries_sub (c : ℂ_[p]) (v w : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    sequenceToTateSeries c (v - w) = sequenceToTateSeries c v - sequenceToTateSeries c w := by
  funext i
  ext M
  show (v - w) (i, M) * (c ^ M.degree)⁻¹ = v (i, M) * (c ^ M.degree)⁻¹ - w (i, M) * (c ^ M.degree)⁻¹
  rw [Pi.sub_apply, sub_mul]

theorem sequenceToTateSeries_smul (c a : ℂ_[p]) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    sequenceToTateSeries c (a • v) = fun i => C a * sequenceToTateSeries c v i := by
  funext i
  ext M
  rw [coeff_C_mul]
  show (a • v) (i, M) * (c ^ M.degree)⁻¹ = a * (v (i, M) * (c ^ M.degree)⁻¹)
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem sequenceToTateSeries_zero (c : ℂ_[p]) : sequenceToTateSeries c (0 : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) = 0 := by
  funext i
  ext M
  show (0 : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) (i, M) * (c ^ M.degree)⁻¹ = 0
  simp

theorem sequenceToTateSeries_sum {ι : Type} (c : ℂ_[p]) (s : Finset ι)
    (v : ι → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    sequenceToTateSeries c (∑ l ∈ s, v l) = ∑ l ∈ s, sequenceToTateSeries c (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sequenceToTateSeries_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sequenceToTateSeries_add, ih]

theorem sequenceToTateSeries_inj (c : ℂ_[p]) (hc : c ≠ 0) {v w : Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
    (h : sequenceToTateSeries c v = sequenceToTateSeries c w) : v = w := by
  funext a
  have := congrArg (fun f => coeff a.2 (f a.1)) h
  simp only [sequenceToTateSeries_coeff] at this
  exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ hc)) this

theorem sequenceToTateSeries_row {v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v) (i : Fin R) :
    Tendsto (fun M : Fin g →₀ ℕ => v (i, M)) cofinite (𝓝 0) :=
  hv.comp (Function.Injective.tendsto_cofinite fun _ _ h => (Prod.mk.inj h).2)

theorem sequenceToTateSeries_mem (c : ℂ_[p]) (hc : c ≠ 0) {v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (i : Fin R) : sequenceToTateSeries c v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := by
  show Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t (sequenceToTateSeries c v i)‖ * t.prod (fun _ e => ‖c‖ ^ e))
    cofinite (𝓝 0)
  simp_rw [sequenceToTateSeries_term c hc v i]
  simpa using (sequenceToTateSeries_row hv i).norm

theorem sequenceToTateSeries_gauss (c : ℂ_[p]) (hc : c ≠ 0) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p])
    (i : Fin R) :
    polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (sequenceToTateSeries c v i) = ⨆ M : Fin g →₀ ℕ, ‖v (i, M)‖ := by
  show (⨆ t : Fin g →₀ ℕ, ‖coeff t (sequenceToTateSeries c v i)‖ * t.prod (fun _ e => ‖c‖ ^ e)) = _
  simp_rw [sequenceToTateSeries_term c hc v i]

theorem vectorGaussNorm_sequenceToTateSeries (c : ℂ_[p]) (hc : c ≠ 0) {v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) : vectorGaussNorm ‖c‖ (sequenceToTateSeries c v) = vectorSupNorm p v := by
  unfold vectorGaussNorm vectorSupNorm
  simp_rw [sequenceToTateSeries_gauss c hc v]
  have hb := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_bdd hv
  rcases isEmpty_or_nonempty (Fin R) with hR | hR
  · haveI : IsEmpty (Fin R × (Fin g →₀ ℕ)) := inferInstance
    simp [Real.iSup_of_isEmpty]
  have hbi : ∀ i, BddAbove (Set.range fun M : Fin g →₀ ℕ => ‖v (i, M)‖) := fun i =>
    hb.mono (by rintro _ ⟨M, rfl⟩; exact ⟨(i, M), rfl⟩)
  apply le_antisymm
  · exact ciSup_le fun i => ciSup_le fun M => le_ciSup hb (i, M)
  · refine ciSup_le fun a => ?_
    refine le_trans (le_ciSup (hbi a.1) a.2) ?_
    refine le_ciSup (f := fun i => ⨆ M : Fin g →₀ ℕ, ‖v (i, M)‖) ?_ a.1
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ciSup_le fun M => hB ⟨(i, M), rfl⟩

theorem sequenceToTateSeries_onto (c : ℂ_[p]) (hc : c ≠ 0) (f : Fin R → MvPowerSeries (Fin g) ℂ_[p])
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    ∃ v, tendstoZeroCofinite p v ∧ sequenceToTateSeries c v = f := by
  refine ⟨fun a => coeff a.2 (f a.1) * c ^ a.2.degree, ?_, ?_⟩
  · unfold tendstoZeroCofinite
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrow : ∀ i, Tendsto (fun M : Fin g →₀ ℕ => ‖coeff M (f i) * c ^ M.degree‖) cofinite
        (𝓝 0) := by
      intro i
      have h := (hf i : MvPowerSeries.IsRestricted (fun _ => ‖c‖) (f i))
      refine h.congr fun M => ?_
      show ‖coeff M (f i)‖ * M.prod (fun _ e => ‖c‖ ^ e) = _
      rw [finsupp_prod_pow_eq_pow_degree, norm_mul, norm_pow]
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun x =>
      lt_of_lt_of_le ha (norm_nonneg _), fun ε hε => ?_⟩
    rw [Filter.eventually_cofinite]
    have hfin : ∀ i, {M : Fin g →₀ ℕ | ¬ ‖coeff M (f i) * c ^ M.degree‖ < ε}.Finite := fun i =>
      Filter.eventually_cofinite.mp ((hrow i).eventually (gt_mem_nhds hε))
    refine (Set.finite_iUnion fun i => (hfin i).image fun M => (i, M)).subset ?_
    rintro ⟨i, M⟩ hk
    exact Set.mem_iUnion.mpr ⟨i, M, hk, rfl⟩
  · funext i
    ext M
    rw [sequenceToTateSeries_coeff]
    show coeff M (f i) * c ^ M.degree * (c ^ M.degree)⁻¹ = coeff M (f i)
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
