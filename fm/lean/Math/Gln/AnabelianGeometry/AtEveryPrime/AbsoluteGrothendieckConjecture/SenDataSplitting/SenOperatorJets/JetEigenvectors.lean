import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem jetAt_senOperator_eq_smul_of_weight_atEveryPrime (hp3 : 2 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hB : Bare p d e R act c up U T0) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0))
    (wv : ℤ) (k : ℕ)
    (hsig : ∀ σ ∈ H, jetCoeffsAt 0 k (semilinearVectorAction₂ p act U σ v) = ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv) • jetCoeffsAt 0 k v)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th u) :
    jetCoeffsAt 0 k (fun r => senDerivation₂ p d e c th (v r) + (T0.mulVec v) r) = (wv : ℂ_[p]) • jetCoeffsAt 0 k v := by
  classical
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  set z : Fin (d + 1 + e) → ℂ_[p] := 0 with hzdef
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
  have hrad : torsionPointRadius p 0 ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ 0
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p 0 := fun i => by simp [hzdef, hr0.le]
  have hz1 : ∀ i, (1 + z i) ^ (p ^ (0 + 1)) = 1 := fun i => by simp [hzdef]
  have hn : 1 ≤ 0 + 1 := le_refl 1
  obtain ⟨Hz, hHzo, -, hHz, Nk, Kk, cc, mm, w, -, heigJ, hspanJ⟩ :=
    hGal.2.2.2.2 (0 + 1) z hz1 k
  have hlev : ∀ σ ∈ Hz, σ ∈ inertiaCongruenceLevelSet p act (0 + 1) := fun σ hσ => hHz σ hσ
  have hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0) :=
    hSen.2.2.1 _ hrad
  have hPin : isSenOperatorAtRadius₄ p d e act c th (torsionPointRadius p 0) H1 U T0 := (hSen.2.2.2.2.2 th u hL).2 0
  have hadd : ∀ v v' : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      jetCoeffsAt z k (v + v') = jetCoeffsAt z k v + jetCoeffsAt z k v' := by
    intro v v' hv hv'
    funext jK
    exact taylorCoeffAt_add hr0 hzm (hv _) (hv' _) _
  have hsmul : ∀ (a : ℂ_[p]) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      jetCoeffsAt z k (fun i => C a * v i) = a • jetCoeffsAt z k v := by
    intro a v _
    funext jK
    exact taylorCoeffAt_C_mul a _ _
  have hbd : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      ∀ j, ‖jetCoeffsAt z k v j‖ ≤ (1 / torsionPointRadius p 0 ^ k) * vectorGaussNorm (torsionPointRadius p 0) v := by
    intro v hv jK
    have h1 := norm_taylorCoeffAt_le hr0 hzm (hv jK.1) jK.2.1
    have h2 : polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p 0) (v jK.1) ≤
        vectorGaussNorm (torsionPointRadius p 0) v := by
      unfold vectorGaussNorm
      exact le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p 0) (v i))
        (Finite.bddAbove_range _) jK.1
    have h3 : torsionPointRadius p 0 ^ k ≤ torsionPointRadius p 0 ^ multiIndexTotalDegree jK.2.1 :=
      pow_le_pow_of_le_one hr0.le hr1.le (mem_multiIndicesDegreeLe_iff.1 jK.2.2)
    have h4 : 0 ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p 0) (v jK.1) :=
      polyradiusGaussNorm_const_radius_nonneg _ _
    calc ‖jetCoeffsAt z k v jK‖
        ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p 0) (v jK.1) / torsionPointRadius p 0 ^ multiIndexTotalDegree jK.2.1 := h1
      _ ≤ vectorGaussNorm (torsionPointRadius p 0) v / torsionPointRadius p 0 ^ k :=
          div_le_div₀ (h4.trans h2) h2 (pow_pos hr0 _) h3
      _ = 1 / torsionPointRadius p 0 ^ k * vectorGaussNorm (torsionPointRadius p 0) v := by ring
  have hact : ∀ σ ∈ Hz, ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      (∀ i, semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) ∧
      jetCoeffsAt z k (semilinearVectorAction₂ p act U σ v) =
        (fun σ => twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)) σ
          fun j => σ • jetCoeffsAt z k v j :=
    fun σ hσ v hv => jet_a_jet_act act U hn z hz1 hr0 hr1 hzm σ (hlev σ hσ) k hv
  let Th : (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) →ₗ[ℂ_[p]]
      (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :=
    { toFun := jetOperator c th z k T0
      map_add' := jetOperator_add hHT hL hr0 hr1 hzm hT0
      map_smul' := fun a y => jetOperator_smul hHT hL hr0 hr1 hzm a y }
  have hTh : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      jetCoeffsAt z k (fun i => senDerivation₂ p d e c th (v i) + (T0 *ᵥ v) i) = Th (jetCoeffsAt z k v) :=
    fun v hv => jet_a_op_jet hHT hL hD0 hHzo hn hz1 hlev hr0 hr1 hzm hT0 hv
  have hemb : ∀ (F : padicIntMvPowerSeries p (d + 1 + e)),
      MvPowerSeries.map (rankOneBaseCp p).ι F ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0) :=
    fun F => mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int F)
  obtain ⟨M, hMdef⟩ : ∃ M : Fin Nk → Fin R → padicComplexPowerSeries p (d + 1 + e),
      M = fun l i => ∑ q, C (cc l q) * MvPowerSeries.map (rankOneBaseCp p).ι (mm l q i) := ⟨_, rfl⟩
  have hM : ∀ l i, M l i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0) := fun l i => by
    rw [hMdef]
    exact Subring.sum_mem _ fun q _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
      (hemb _)
  let res : (Fin R → (Fin (d + 1 + e) →₀ ℕ) → ℂ_[p]) →ₗ[ℂ_[p]]
      (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :=
    { toFun := fun J jK => J jK.1 jK.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπemb : ∀ F : Fin R → padicIntMvPowerSeries p (d + 1 + e),
      jetCoeffsAt z k (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (F i)) = res (padicSeriesVecJet p k z F) :=
    fun F => a_jet_emb z F
  have hπM : ∀ l, jetCoeffsAt z k (M l) =
      ∑ q, cc l q • jetCoeffsAt z k (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (mm l q i)) := by
    intro l
    rw [hMdef]
    exact a_jet_lin hr0 hzm (cc l) _ (fun q i => hemb _)
  have hπM' : ∀ l, jetCoeffsAt z k (M l) = res (∑ q, cc l q • padicSeriesVecJet p k z (mm l q)) := by
    intro l
    rw [hπM, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, hπemb]
  have hMeig : ∀ σ ∈ Hz, ∀ l,
      (fun σ => twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)) σ
        (fun j => σ • jetCoeffsAt z k (M l) j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • jetCoeffsAt z k (M l) := by
    intro σ hσ l
    have hq : ∀ q, twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)
        (fun j => σ • jetCoeffsAt z k (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (mm l q i)) j) =
        res (padicSeriesVecJet p k z ((U σ).mulVec fun i => openActionSubst p act σ (mm l q i))) := by
      intro q
      rw [← (hact σ hσ _ (fun i => hemb _)).2, semilinearVectorAction_map_iota, hπemb]
    show twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)
        (fun j => σ • jetCoeffsAt z k (M l) j) = _
    rw [hπM' l]
    rw [← hπM' l, hπM l, inertia_smul_sum_smul_apply, map_sum]
    have hsum : ∑ q, twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)
        ((σ • cc l q) • fun j => σ • jetCoeffsAt z k
          (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (mm l q i)) j) =
        res (∑ q, (σ • cc l q) • padicSeriesVecJet p k z ((U σ).mulVec fun i => openActionSubst p act σ (mm l q i))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul, hq]
    rw [hsum, heigJ σ hσ l, map_smul, ← hπM' l, hπM l]
  have hspan : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p 0)) →
      jetCoeffsAt z k v ∈ Submodule.span ℂ_[p] (Set.range fun l => jetCoeffsAt z k (M l)) := by
    intro v hv
    set J : Fin R → (Fin (d + 1 + e) →₀ ℕ) → ℂ_[p] :=
      fun r I => if multiIndexTotalDegree I ≤ k then taylorCoeffAt z (v r) I else 0 with hJ
    have hsupp : ∀ r I, k < multiIndexTotalDegree I → J r I = 0 := fun r I hI => by
      simp [hJ, not_le.2 hI]
    have h1 := hspanJ J hsupp
    have h2 := Submodule.mem_map_of_mem (f := res) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have e1 : res J = jetCoeffsAt z k v := by
      funext jK
      show (if multiIndexTotalDegree jK.2.1 ≤ k then taylorCoeffAt z (v jK.1) jK.2.1 else 0) = _
      rw [if_pos (mem_multiIndicesDegreeLe_iff.1 jK.2.2)]
      rfl
    have e2 : (⇑res ∘ fun l => ∑ q, cc l q • padicSeriesVecJet p k z (mm l q)) =
        fun l => jetCoeffsAt z k (M l) := by
      funext l
      exact (hπM' l).symm
    rwa [e1, e2] at h2
  obtain ⟨κ, hκ, a, hli, hThe, hspe⟩ := jet_eigenvector_generation act c th hD0 (fun v => jetCoeffsAt z k v)
    (fun σ => twistedActionJetMap (k := k) (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z)) Th M w hHzo hadd hsmul
    hbd hact hTh hM hMeig hspan hPin
  obtain ⟨cv, hcv⟩ := hspe v hv
  have hHc : IsOpen ((H ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHzo
  have hrel : ∀ σ ∈ H ⊓ Hz, ∀ t, (σ • cv t) * (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w (a t) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv * cv t := by
    intro σ hσ
    have e1 := (hact σ hσ.2 v hv).2
    rw [hsig σ hσ.1, hcv, inertia_smul_sum_smul_apply, map_sum] at e1
    have e2 : ∑ t, ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv * cv t) • jetCoeffsAt z k (M (a t)) =
        ∑ t, ((σ • cv t) * (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w (a t)) • jetCoeffsAt z k (M (a t)) := by
      have lhs : ∑ t, ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv * cv t) • jetCoeffsAt z k (M (a t)) =
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv • ∑ t, cv t • jetCoeffsAt z k (M (a t)) := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul]
      rw [lhs, e1]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, hMeig σ hσ.2 (a t), smul_smul]
    intro t
    have := (Fintype.linearIndependent_iff.mp hli)
      (fun t => (σ • cv t) * (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w (a t) -
        (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wv * cv t) (by
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [e2, sub_self]) t
    exact sub_eq_zero.mp this
  have hkill : ∀ t, (w (a t) : ℤ) ≠ wv → cv t = 0 := by
    intro t ht
    refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (by omega) (H ⊓ Hz) ((w (a t) : ℤ) - wv) (cv t) hHc (sub_ne_zero.mpr ht) ?_
    intro σ hσ
    have hχ : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
      have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_ne (p := p) σ 1
      rwa [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_one] at this
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_sub₀ hχ, zpow_natCast]
    have := hrel σ hσ t
    field_simp
    rw [mul_comm, this]
  rw [hTh v hv, hcv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, hThe t, smul_smul, smul_smul]
  by_cases ht : (w (a t) : ℤ) = wv
  · rw [← ht]; push_cast; ring_nf
  · rw [hkill t ht, mul_zero, zero_mul]

end

end AbsoluteGrothendieck.W71.Sn
