import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem finsupp_single_apply_zero_fin_one (m : Fin 1 →₀ ℕ) : Finsupp.single 0 (m 0) = m := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp

theorem finsupp_prod_pow_fin_one (r : ℝ) (m : Fin 1 →₀ ℕ) : m.prod (fun _ e => r ^ e) = r ^ (m 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem coeff_seqToPowerSeries {R : ℕ} (c : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) (i : Fin R)
    (m : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff m (seqToPowerSeries p c v i : MvPowerSeries (Fin 1) ℂ_[p]) =
      v (i, m 0) * (c ^ m 0)⁻¹ := rfl

theorem norm_coeff_seqToPowerSeries_mul {R : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) (v : Fin R × ℕ → ℂ_[p]) (i : Fin R)
    (m : Fin 1 →₀ ℕ) :
    ‖MvPowerSeries.coeff m (seqToPowerSeries p c v i : MvPowerSeries (Fin 1) ℂ_[p])‖ *
      m.prod (fun _ e => ‖c‖ ^ e) = ‖v (i, m 0)‖ := by
  rw [coeff_seqToPowerSeries, finsupp_prod_pow_fin_one, norm_mul, norm_inv, norm_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)), mul_one]

theorem seqToPowerSeries_add {R : ℕ} (c : ℂ_[p]) (v w : Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (v + w) = seqToPowerSeries p c v + seqToPowerSeries p c w := by
  funext i
  ext m
  show (v + w) (i, m 0) * (c ^ m 0)⁻¹ = v (i, m 0) * (c ^ m 0)⁻¹ + w (i, m 0) * (c ^ m 0)⁻¹
  rw [Pi.add_apply, add_mul]

theorem seqToPowerSeries_sub {R : ℕ} (c : ℂ_[p]) (v w : Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (v - w) = seqToPowerSeries p c v - seqToPowerSeries p c w := by
  funext i
  ext m
  show (v - w) (i, m 0) * (c ^ m 0)⁻¹ = v (i, m 0) * (c ^ m 0)⁻¹ - w (i, m 0) * (c ^ m 0)⁻¹
  rw [Pi.sub_apply, sub_mul]

theorem seqToPowerSeries_smul {R : ℕ} (c a : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (a • v) = fun i => MvPowerSeries.C a * seqToPowerSeries p c v i := by
  funext i
  ext m
  rw [MvPowerSeries.coeff_C_mul]
  show (a • v) (i, m 0) * (c ^ m 0)⁻¹ = a * (v (i, m 0) * (c ^ m 0)⁻¹)
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem seqToPowerSeries_zero {R : ℕ} (c : ℂ_[p]) : seqToPowerSeries p c (0 : Fin R × ℕ → ℂ_[p]) = 0 := by
  funext i
  ext m
  show (0 : Fin R × ℕ → ℂ_[p]) (i, m 0) * (c ^ m 0)⁻¹ = 0
  simp

theorem seqToPowerSeries_injective {R : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) {v w : Fin R × ℕ → ℂ_[p]}
    (h : seqToPowerSeries p c v = seqToPowerSeries p c w) : v = w := by
  funext a
  have := congrArg (fun f => MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) a.2)
    (f a.1 : MvPowerSeries (Fin 1) ℂ_[p])) h
  simp only [coeff_seqToPowerSeries, Finsupp.single_eq_same] at this
  exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ hc)) this

theorem tendsto_row_of_tendstoZeroCofinite {R : ℕ} {v : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) (i : Fin R) :
    Tendsto (fun k : ℕ => v (i, k)) cofinite (𝓝 0) :=
  hv.comp (Function.Injective.tendsto_cofinite fun _ _ h => (Prod.mk.inj h).2)

theorem finsupp_apply_zero_injective : Function.Injective (fun m : Fin 1 →₀ ℕ => m 0) := by
  intro m m' h
  rw [← finsupp_single_apply_zero_fin_one m, ← finsupp_single_apply_zero_fin_one m']
  exact congrArg _ h

theorem seqToPowerSeries_mem_tateAlgebra {R : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) {v : Fin R × ℕ → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (i : Fin R) :
    seqToPowerSeries p c v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ := by
  show Tendsto (fun t : Fin 1 →₀ ℕ => ‖MvPowerSeries.coeff t
    (seqToPowerSeries p c v i : MvPowerSeries (Fin 1) ℂ_[p])‖ * t.prod (fun _ e => ‖c‖ ^ e)) cofinite (𝓝 0)
  simp_rw [norm_coeff_seqToPowerSeries_mul c hc v i]
  have h1 : Tendsto (fun k : ℕ => ‖v (i, k)‖) cofinite (𝓝 0) := by
    simpa using (tendsto_row_of_tendstoZeroCofinite hv i).norm
  exact h1.comp (finsupp_apply_zero_injective.tendsto_cofinite)

theorem bddAbove_norm_of_tendstoZeroCofinite {R : ℕ} {v : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    BddAbove (Set.range fun a => ‖v a‖) := by
  have h : Tendsto (fun a => ‖v a‖) cofinite (𝓝 0) := by simpa using hv.norm
  exact h.bddAbove_range_of_cofinite

theorem gaussNorm_seqToPowerSeries {R : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) {v : Fin R × ℕ → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (i : Fin R) :
    polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => ‖c‖) (seqToPowerSeries p c v i) = ⨆ k : ℕ, ‖v (i, k)‖ := by
  show (⨆ t : Fin 1 →₀ ℕ, ‖MvPowerSeries.coeff t (seqToPowerSeries p c v i : MvPowerSeries (Fin 1) ℂ_[p])‖ *
    t.prod (fun _ e => ‖c‖ ^ e)) = _
  simp_rw [norm_coeff_seqToPowerSeries_mul c hc v i]
  exact (Function.Surjective.iSup_comp (fun k => ⟨Finsupp.single 0 k, by simp⟩)
    (fun k => ‖v (i, k)‖))

theorem vectorGaussNorm_seqToPowerSeries {R : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) {v : Fin R × ℕ → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) : vectorGaussNorm ‖c‖ (seqToPowerSeries p c v) = vectorSupNorm p v := by
  unfold vectorGaussNorm vectorSupNorm
  simp_rw [gaussNorm_seqToPowerSeries c hc hv]
  have hb := bddAbove_norm_of_tendstoZeroCofinite hv
  rcases isEmpty_or_nonempty (Fin R) with hR | hR
  · haveI : IsEmpty (Fin R × ℕ) := inferInstance
    simp [Real.iSup_of_isEmpty]
  have hbi : ∀ i, BddAbove (Set.range fun k : ℕ => ‖v (i, k)‖) := fun i =>
    hb.mono (by rintro _ ⟨k, rfl⟩; exact ⟨(i, k), rfl⟩)
  apply le_antisymm
  · refine ciSup_le fun i => ciSup_le fun k => le_ciSup hb (i, k)
  · refine ciSup_le fun a => ?_
    refine le_trans (le_ciSup (hbi a.1) a.2) ?_
    refine le_ciSup (f := fun i => ⨆ k : ℕ, ‖v (i, k)‖) ?_ a.1
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ciSup_le fun k => hB ⟨(i, k), rfl⟩

theorem seqToPowerSeriesIsometry_holds : seqToPowerSeriesIsometry := by
  intro p _ R c hc0 hc1
  have hc : c ≠ 0 := norm_pos_iff.mp hc0
  refine ⟨fun v hv => ⟨fun i => seqToPowerSeries_mem_tateAlgebra c hc hv i, vectorGaussNorm_seqToPowerSeries c hc hv⟩, ?_⟩
  intro f hf
  refine ⟨fun a => MvPowerSeries.coeff (Finsupp.single 0 a.2) (f a.1 : MvPowerSeries (Fin 1) ℂ_[p])
    * c ^ a.2, ?_, ?_⟩
  · unfold tendstoZeroCofinite
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrow : ∀ i, Tendsto (fun k : ℕ => ‖MvPowerSeries.coeff (Finsupp.single 0 k)
        (f i : MvPowerSeries (Fin 1) ℂ_[p]) * c ^ k‖) cofinite (𝓝 0) := by
      intro i
      have h := (hf i : MvPowerSeries.IsRestricted (fun _ => ‖c‖) (f i : MvPowerSeries (Fin 1) ℂ_[p]))
      have h2 := h.comp (Function.Injective.tendsto_cofinite
        (f := fun k : ℕ => (Finsupp.single (0 : Fin 1) k)) (Finsupp.single_injective 0))
      refine h2.congr fun k => ?_
      show ‖MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (f i : MvPowerSeries (Fin 1) ℂ_[p])‖ *
        (Finsupp.single (0 : Fin 1) k).prod (fun _ e => ‖c‖ ^ e) = _
      rw [finsupp_prod_pow_fin_one, Finsupp.single_eq_same, norm_mul, norm_pow]
      rfl
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun x =>
      lt_of_lt_of_le ha (norm_nonneg _), fun ε hε => ?_⟩
    rw [Filter.eventually_cofinite]
    have hfin : ∀ i, {k : ℕ | ¬ ‖MvPowerSeries.coeff (Finsupp.single 0 k)
        (f i : MvPowerSeries (Fin 1) ℂ_[p]) * c ^ k‖ < ε}.Finite := fun i =>
      Filter.eventually_cofinite.mp ((hrow i).eventually (gt_mem_nhds hε))
    refine (Set.finite_iUnion fun i => (hfin i).image fun k => (i, k)).subset ?_
    rintro ⟨i, k⟩ hk
    exact Set.mem_iUnion.mpr ⟨i, k, hk, rfl⟩
  · funext i
    refine MvPowerSeries.ext (fun m : Fin 1 →₀ ℕ => ?_)
    show (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (m 0)) (f i : MvPowerSeries (Fin 1) ℂ_[p]) *
      c ^ (m 0)) * (c ^ m 0)⁻¹ = MvPowerSeries.coeff m (f i : MvPowerSeries (Fin 1) ℂ_[p])
    rw [finsupp_single_apply_zero_fin_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem norm_sharpRadiusElement_pos_lt_one {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    0 < ‖sharpRadiusElement p TD vb n‖ ∧ ‖sharpRadiusElement p TD vb n‖ < 1 := by
  unfold sharpRadiusElement
  rw [TD.sharp_norm]
  set y := (iterateFrobeniusEquiv Cb p (n + 2)).symm vb
  have hyp : y ^ (p ^ (n + 2)) = vb := by
    have := (iterateFrobeniusEquiv Cb p (n + 2)).apply_symm_apply vb
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this
  have hN : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hn : ‖y‖ ^ (p ^ (n + 2)) = ‖vb‖ := by rw [← norm_pow, hyp]
  constructor
  · rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hN] at hn; linarith
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := p ^ (n + 2)) h
    linarith

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
