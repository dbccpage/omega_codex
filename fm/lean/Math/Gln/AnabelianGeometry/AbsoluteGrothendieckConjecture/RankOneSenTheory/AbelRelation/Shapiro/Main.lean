import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Compactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheoremStatement

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries
  Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem taylor_eval_zero_eq_iota_constantCoeff {h : ℕ} (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p 0 f 0 = (rankOneBaseCp p).ι (constantCoeff f) := by
  classical
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single 0 (fun J hJ => ?_)]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]

theorem isTorsionPointOfLevel_zero {h : ℕ} (n : ℕ) : isTorsionPointOfLevel p n (0 : Fin h → ℂ_[p]) :=
  fun i => by simp

theorem isTorsionPointOfLevel_succ {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) :
    isTorsionPointOfLevel p (n + 1) z := fun i => by rw [pow_succ, pow_mul, hz i, one_pow]

theorem rankOneBaseCp_iota_injective₂ : Function.Injective (rankOneBaseCp p).ι :=
  (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe).injective

theorem constantCoeff_actionSubst {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) : constantCoeff (latticeActionSubst p act σ f) = constantCoeff f := by
  apply rankOneBaseCp_iota_injective₂
  rw [← taylor_eval_zero_eq_iota_constantCoeff, ← taylor_eval_zero_eq_iota_constantCoeff, ev_sub_tors act σ (isTorsionPointOfLevel_zero 0) f]
  congr 1
  funext i
  simp [matrixTorsionPoint]

theorem actionSubst_map_sub {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (f g : padicIntMvPowerSeries p h) :
    latticeActionSubst p act σ (f - g) = latticeActionSubst p act σ f - latticeActionSubst p act σ g := by
  unfold latticeActionSubst
  rw [← coe_substAlgHom (sub_hs p (latticeActionMatrixEntry p act σ)), map_sub]

theorem actionSubst_C {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (c : ℤ_[p]) : latticeActionSubst p act σ (C c) = C c := by
  unfold latticeActionSubst
  rw [← coe_substAlgHom (sub_hs p (latticeActionMatrixEntry p act σ))]
  exact (substAlgHom (sub_hs p (latticeActionMatrixEntry p act σ))).commutes c

theorem constantCoeff_mem_span_pow_of_mem_pow {h k : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) :
    constantCoeff f ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  have hmap : Ideal.map (constantCoeff : padicIntMvPowerSeries p h →+* ℤ_[p]) (padicSeriesMaximalIdeal p h) ≤
      Ideal.span {(p : ℤ_[p])} := by
    unfold padicSeriesMaximalIdeal
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [constantCoeff_C]
      exact Ideal.mem_span_singleton_self _
    · rw [constantCoeff_X]
      exact Ideal.zero_mem _
  have h2 : Ideal.map (constantCoeff : padicIntMvPowerSeries p h →+* ℤ_[p]) (padicSeriesMaximalIdeal p h ^ k) ≤
      Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hmap k
  exact h2 (Ideal.mem_map_of_mem _ hf)

theorem shapiro_additiveCocycleTorsionConstantForm_of_identity (hId : torsionIdentityTheorem p) : ShapiroTorsionConstantCocycleForm p := by
  classical
  intro h act H0 ν _hp2 _hH0 hA _hcont hcoc hν hGn
  set la : padicInertiaSubgroup p → ℤ_[p] := fun σ => constantCoeff (ν σ) with hladef
  have hla : ∀ σ ∈ H0, ∀ τ ∈ H0, la (σ * τ) = la σ + la τ := fun σ hσ τ hτ => by
    simp only [hladef]
    rw [hcoc σ hσ τ hτ, map_add, constantCoeff_actionSubst]
  set ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h := fun σ => ν σ - C (la σ) with hν'def
  have hcoc' : ∀ σ ∈ H0, ∀ τ ∈ H0, ν' (σ * τ) = ν' σ + latticeActionSubst p act σ (ν' τ) :=
    fun σ hσ τ hτ => by
      simp only [hν'def]
      rw [hcoc σ hσ τ hτ, hla σ hσ τ hτ, actionSubst_map_sub, actionSubst_C, map_add]
      ring
  have hvan : ∀ n, ∃ Gn : Subgroup (padicInertiaSubgroup p), IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ Gn ≤ H0 ∧
      ∀ σ ∈ Gn, ∀ z, isTorsionPointOfLevel p n z → padicSeriesTaylorCoeff p z (ν' σ) 0 = 0 := fun n => by
    obtain ⟨Gn, ho, hle, hz⟩ := hGn n
    refine ⟨Gn, ho, hle, fun σ hσ z hzt => ?_⟩
    simp only [hν'def]
    rw [← torsionPointEvalRingHom_apply hzt, map_sub, torsionPointEvalRingHom_apply hzt, hz σ hσ z hzt, taylor_eval_zero_eq_iota_constantCoeff,
      torsionPointEvalRingHom_C]
    exact sub_self _
  let K : ℕ → Set ((Fin h →₀ ℕ) → ℤ_[p]) := fun n =>
    {b | ∀ σ ∈ H0, ∀ z, isTorsionPointOfLevel p n z →
      padicSeriesTaylorCoeff p z (ν' σ) 0 = padicSeriesTaylorCoeff p z (latticeActionSubst p act σ b) 0 - padicSeriesTaylorCoeff p z b 0}
  have hanti : ∀ n, K (n + 1) ⊆ K n := fun n b hb σ hσ z hz => hb σ hσ z (isTorsionPointOfLevel_succ hz)
  have hne : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨Gn, ho, hle, hz⟩ := hvan n
    obtain ⟨b, hb⟩ := shapiro_lemma_finite_level act (fun σ a ha i => hA σ i a ha) H0 ν' hcoc' n Gn ho hle hz
    exact ⟨b, hb⟩
  have hcl : ∀ n, IsClosed (K n) := fun n => by
    have e : K n = ⋂ σ : padicInertiaSubgroup p, ⋂ (_ : σ ∈ H0), ⋂ z : Fin h → ℂ_[p], ⋂ (hz : isTorsionPointOfLevel p n z),
        {b : (Fin h →₀ ℕ) → ℤ_[p] | padicSeriesTaylorCoeff p z (ν' σ) 0 =
          padicSeriesTaylorCoeff p (matrixTorsionPoint n (Matrix.of (latticeActionMatrixEntry p act σ)) z) (b : padicIntMvPowerSeries p h) 0 -
            padicSeriesTaylorCoeff p z (b : padicIntMvPowerSeries p h) 0} := by
      ext b
      simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hb σ hσ z hz
        exact (hb σ hσ z hz).trans
          (congrArg (fun x => x - padicSeriesTaylorCoeff p z b 0) (ev_sub_tors act σ hz b))
      · intro hb σ hσ z hz
        exact (hb σ hσ z hz).trans
          (congrArg (fun x => x - padicSeriesTaylorCoeff p z b 0) (ev_sub_tors act σ hz b).symm)
    rw [e]
    refine isClosed_iInter fun σ => isClosed_iInter fun _ => isClosed_iInter fun z =>
      isClosed_iInter fun hz => isClosed_eq continuous_const ?_
    exact (taylor_continuous_eval_coeff_padicInt _ (norm_lt_one_of_isTorsionPointOfLevel (tors_st _ hz))).sub
      (taylor_continuous_eval_coeff_padicInt z (norm_lt_one_of_isTorsionPointOfLevel hz))
  obtain ⟨b, hb⟩ := exists_mem_of_antitone_isClosed K hanti hne hcl
  have hsmall : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → ‖la σ‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
    fun k => (hν k).mono fun σ hσ hσH => by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow]
      exact constantCoeff_mem_span_pow_of_mem_pow (hσ hσH)
  have hlac : ContinuousOn la H0 := by
    intro σ0 hσ0
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    have hT : Tendsto (fun σ => σ0⁻¹ * σ) (𝓝 σ0) (𝓝 1) := by
      have h := (continuous_const_mul σ0⁻¹).tendsto σ0
      rwa [inv_mul_cancel] at h
    have h1 := hT.eventually (hsmall k)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with σ hσ hσH
    have hmem : σ0⁻¹ * σ ∈ H0 := H0.mul_mem (H0.inv_mem hσ0) hσH
    have e : la σ = la σ0 + la (σ0⁻¹ * σ) := by
      rw [← hla σ0 hσ0 _ hmem, mul_inv_cancel_left]
    rw [dist_eq_norm, e, add_sub_cancel_left]
    exact lt_of_le_of_lt (hσ hmem) hk
  let bb : padicIntMvPowerSeries p h := b
  have hb' : ∀ n, ∀ σ ∈ H0, ∀ z, isTorsionPointOfLevel p n z →
      padicSeriesTaylorCoeff p z (ν' σ) 0 = padicSeriesTaylorCoeff p z (latticeActionSubst p act σ bb) 0 - padicSeriesTaylorCoeff p z bb 0 :=
    fun n => hb n
  refine ⟨bb, la, hlac, hla, fun σ hσ => ?_⟩
  have hg : ν' σ - (latticeActionSubst p act σ bb - bb) = 0 := hId h _ fun n z hz => by
    have e := hb' n σ hσ z hz
    rw [← torsionPointEvalRingHom_apply hz, map_sub (torsionPointEvalRingHom z hz) (ν' σ) (latticeActionSubst p act σ bb - bb),
      map_sub (torsionPointEvalRingHom z hz) (latticeActionSubst p act σ bb) bb, torsionPointEvalRingHom_apply hz, torsionPointEvalRingHom_apply hz,
      torsionPointEvalRingHom_apply hz, e, sub_self]
  simp only [hν'def] at hg
  linear_combination hg

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
