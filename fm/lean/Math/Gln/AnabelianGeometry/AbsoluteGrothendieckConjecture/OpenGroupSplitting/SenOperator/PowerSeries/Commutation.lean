import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.PinnedOperatorCommutation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem galoisSubstSeries_mul₃ (σ τ : padicInertiaSubgroup p) (ha : a (σ * τ) = a τ * a σ)
    (k : Fin g) : galoisSubstSeries p a (σ * τ) k = galoisSubst p a σ (galoisSubstSeries p a τ k) := by
  apply mvPowerSeries_map_injective padicIntToPadic_inj
  rw [map_galoisSubstSeries, map_galoisSubst_eq_subst, map_galoisSubstSeries, matrixSubstSeriesOver_comp, ha]

theorem isSubstAction_mul_apply (hY : isSubstAction Y a) (σ τ : padicInertiaSubgroup p)
    (ha : a (σ * τ) = a τ * a σ) (f : (MvPowerSeries (Fin g) ℂ_[p])) : Y (σ * τ) f = Y σ (Y τ f) := by
  rw [hY, hY, hY]
  unfold semilinearSeriesAction
  rw [MvPowerSeries.map_subst (hasSubst_map_galoisSubstSeries₂ τ)]
  simp only [map_inertia_map_padicInt_series]
  rw [subst_comp_subst_apply (hasSubst_map_galoisSubstSeries₂ τ) (hasSubst_map_galoisSubstSeries₂ σ)]
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ) f) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ * τ)) f := by
    ext I
    simp only [coeff_map, MulSemiringAction.toRingHom_apply, mul_smul]
  rw [e1]
  congr 1
  funext k
  rw [galoisSubstSeries_mul₃ σ τ ha, galoisSubst, MvPowerSeries.map_subst (galoisSubstSeries_hasSubst a σ)]

theorem cocycleTwistedAction_mul₂ (hY : isSubstAction Y a) (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    cocycleTwistedAction Y (cocyclePadicComplexCoeff U) (σ * τ) v = cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v) := by
  unfold cocycleTwistedAction
  rw [substAction_mulVec hY, Matrix.mulVec_mulVec, ← cocyclePadicComplexCoeff_mul hY hcoc hσ hτ]
  congr 1
  funext i
  exact isSubstAction_mul_apply hY σ τ (ha σ hσ τ hτ) (v i)

theorem differenceQuotient_cocycleTwistedAction_conj (D : radiusDerivativeData Y a H U c Th E)
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) {v w : Fin R → (MvPowerSeries (Fin g) ℂ_[p])}
    (hd : hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U) v w) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U) (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v) (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ w) := by
  obtain ⟨hv, hw, Hv, hHv, hHvH, hfix, hlim⟩ := hd
  set cj : padicInertiaSubgroup p → padicInertiaSubgroup p := fun σ => τ⁻¹ * σ * τ with hcj
  have hcc : Continuous cj := (continuous_const.mul continuous_id).mul continuous_const
  set Hv' : Subgroup (padicInertiaSubgroup p) := Hv.comap (MulAut.conj τ⁻¹).toMonoidHom with hHv'
  have hmem : ∀ σ, σ ∈ Hv' ↔ cj σ ∈ Hv := by
    intro σ
    rw [hHv', Subgroup.mem_comap]
    simp [hcj]
  have hHv'H : ∀ σ ∈ Hv', σ ∈ H := by
    intro σ hσ
    have h1 : cj σ ∈ H := hHvH ((hmem σ).1 hσ)
    have : σ = τ * cj σ * τ⁻¹ := by simp [hcj, mul_assoc]
    rw [this]
    exact H.mul_mem (H.mul_mem hτ h1) (H.inv_mem hτ)
  have hconj : ∀ σ ∈ Hv', cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v) =
      cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) (cj σ) v) := by
    intro σ hσ
    have hσ0 : σ ∈ H := hHv'H σ hσ
    have hc0 : cj σ ∈ H := hHvH ((hmem σ).1 hσ)
    rw [← cocycleTwistedAction_mul₂ D.hY ha hcoc hσ0 hτ, ← cocycleTwistedAction_mul₂ D.hY ha hcoc hτ hc0]
    congr 1
    simp [hcj, mul_assoc]
  have hvb := fun σ => vectorGaussNorm_cocycleTwistedAction_le D.hR D.hY D.hc0 D.hc1 U σ v hv
  refine ⟨(hvb τ).1, (vectorGaussNorm_cocycleTwistedAction_le D.hR D.hY D.hc0 D.hc1 U τ w hw).1, Hv', ?_, hHv'H, ?_, ?_⟩
  · have : (Hv' : Set (padicInertiaSubgroup p)) = cj ⁻¹' (Hv : Set (padicInertiaSubgroup p)) := by
      ext σ
      exact hmem σ
    rw [this]
    exact hHv.preimage hcc
  · intro σ hσ hχ
    rw [hconj σ hσ, hfix (cj σ) ((hmem σ).1 hσ) (by rw [chi_inertia_conj₂]; exact hχ)]
  · set F : padicInertiaSubgroup p → Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun σ => fun i =>
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ v i - v i) - w i with hF
    have hFm : ∀ σ i, F σ i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := fun σ i =>
      Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _)
        (Subring.sub_mem _ ((hvb σ).1 i) (hv i))) (hw i)
    have htc : Tendsto cj (𝓝[{σ | σ ∈ Hv' ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1)
        (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : cj 1 = 1 := by simp [hcj]
        have := hcc.tendsto 1
        rw [h1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact ⟨(hmem σ).1 hσ.1, by rw [chi_inertia_conj₂]; exact hσ.2⟩
    have hlim' := hlim.comp htc
    refine squeeze_zero' (Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have heq : (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v) i - cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v i) -
          cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ w i) = cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ (F (cj σ)) := by
      rw [hconj σ hσ.1, hF]
      simp only
      rw [chi_inertia_conj₂]
      have e1 : (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) (cj σ) v i - v i) - w i) =
          (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
            (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) (cj σ) v - v) i) - w := rfl
      rw [e1, cocycleTwistedAction_sub D.hY, cocycleTwistedAction_C_mul D.hY, cocycleTwistedAction_sub D.hY,
        inertia_smul_inv_padicInt]
      rfl
    rw [heq]
    exact (vectorGaussNorm_cocycleTwistedAction_le D.hR D.hY D.hc0 D.hc1 U τ _ (hFm (cj σ))).2


theorem cocycle_mul_map_senOperator_eq_derivation_add (D : radiusDerivativeData Y a H U c Th E) (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1)
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} (hEdadd : ∀ f f', Ed (f + f') = Ed f + Ed f')
    (hEdmul : ∀ f f', Ed (f * f') = Ed f * f' + f * Ed f')
    (hEdmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hEdact : ∀ τ ∈ H, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Y τ (Ed f) = Ed (Y τ f))
    {T : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])} (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hPin : isSenOperatorAtRadius Y Ed ‖c‖ H (cocyclePadicComplexCoeff U) T) :
    ∀ τ ∈ H, cocyclePadicComplexCoeff U τ * T.map (Y τ) =
      (cocyclePadicComplexCoeff U τ).map Ed + T * cocyclePadicComplexCoeff U τ := by
  intro τ hτ
  have hr0 : 0 < ‖c‖ := D.hc0
  have hr1 : ‖c‖ < 1 := D.hc1
  set r := ‖c‖ with hrdef
  set A := cocyclePadicComplexCoeff U τ with hA
  set Dd : (MvPowerSeries (Fin g) ℂ_[p]) → (MvPowerSeries (Fin g) ℂ_[p]) := Ed with hDd
  set M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]) := A * T.map (Y τ) - (A.map Dd + T * A) with hM
  have hadd : ∀ f g, Y τ (f + g) = Y τ f + Y τ g := fun f g => by
    rw [substActionRingHom_apply D.hY, map_add, ← substActionRingHom_apply D.hY, ← substActionRingHom_apply D.hY]
  have hkey : ∀ v w, hasSenDerivative Y r H (cocyclePadicComplexCoeff U) v w → M.mulVec (fun i => Y τ (v i)) = 0 := by
    intro v w hd
    have h1 := hPin.1 v w hd
    have h2 := hPin.1 _ _ (differenceQuotient_cocycleTwistedAction_conj D ha hcoc hτ hd)
    set x : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun i => Y τ (v i) with hx
    have hrv : cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ v = A.mulVec x := rfl
    have hrw : cocycleTwistedAction Y (cocyclePadicComplexCoeff U) τ w =
        A.mulVec ((fun i => Dd (x i)) + (T.map (Y τ)).mulVec x) := by
      show A.mulVec (fun i => Y τ (w i)) = _
      congr 1
      rw [h1]
      funext i
      simp only [Pi.add_apply]
      rw [hadd, hEdact τ hτ (v i) (hd.1 i)]
      exact congrArg₂ (· + ·) rfl (congrFun (substAction_mulVec D.hY τ T v) i)
    rw [hrw, hrv] at h2
    have h3 : (fun i => Dd (A.mulVec x i)) =
        (A.map Dd).mulVec x + A.mulVec (fun i => Dd (x i)) :=
      derivation_mulVec₂ hEdadd hEdmul A x
    have h4 : A.mulVec ((fun i => Dd (x i)) + (T.map (Y τ)).mulVec x) =
        ((A.map Dd).mulVec x + A.mulVec (fun i => Dd (x i))) + T.mulVec (A.mulVec x) := by
      rw [h2]
      funext i
      simp only [Pi.add_apply]
      rw [congrFun h3 i]
      rfl
    rw [Matrix.mulVec_add] at h4
    rw [hM, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h5 : A.mulVec ((T.map (Y τ)).mulVec x) =
        (A.map Dd).mulVec x + T.mulVec (A.mulVec x) := by
      have := h4
      rw [add_comm ((A.map Dd).mulVec x), add_assoc] at this
      exact add_left_cancel this
    rw [h5, sub_self]
  have hAm : ∀ i j, A i j ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i j =>
    map_padicInt_mem_tateAlgebra hr0 hr1 (U τ i j)
  have hTm : ∀ i j, T.map (Y τ) i j ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i j =>
    (gaussNorm_substAction_le D.hY hr0 hr1 τ _ (hT i j)).1
  have hMm : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
    intro i j
    rw [hM]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    refine Subring.sub_mem _ (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hAm i k) (hTm k j))
      (Subring.add_mem _ (hEdmem _ (hAm i j))
        (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hT i k) (hAm k j)))
  set B : ℝ := ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) with hB
  have hgn : ∀ f : (MvPowerSeries (Fin g) ℂ_[p]), 0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) f := fun f => polyradiusGaussNorm_nonneg _ f
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgn _
  have hBM : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ B := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hgn (M i j))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin g => r) (M i j))
      (fun j _ => hgn _) (Finset.mem_univ j)
  have hcol : ∀ j, M.mulVec (Pi.single j 1) = 0 := by
    intro j
    set e : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := Pi.single j 1 with he
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => pi_single_one_mem_tateAlgebraEqualRadius (c := c) j i
    set z : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun i => Y τ⁻¹ (e i) with hz
    have hzm : ∀ i, z i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
      (gaussNorm_substAction_le D.hY hr0 hr1 τ⁻¹ _ (hem i)).1
    have hez : ∀ i, Y τ (z i) = e i := by
      intro i
      rw [hz]
      simp only
      rw [← isSubstAction_mul_apply D.hY τ τ⁻¹ (ha τ hτ τ⁻¹ (H.inv_mem hτ)), mul_inv_cancel, substAction_one D.hY ha1]
    have hMem : ∀ i, M.mulVec e i ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
      (vectorGaussNorm_mulVec_le hr0 M B hB0 hMm hBM e hem).1
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, b, u, hu, hlt⟩ := hPin.2 z hzm ε hε
      choose wl hwl using hu
      set s : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun i => ∑ l, C (b l) * u l i with hs
      have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun l i => (hwl l).1 i
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hum l i)
      set x : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun i => Y τ (s i) with hxd
      have hx : x = ∑ l, (C (τ • b l) : (MvPowerSeries (Fin g) ℂ_[p])) • (fun i => Y τ (u l i)) := by
        funext i
        rw [hxd, hs]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [substActionRingHom_apply D.hY, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ← substActionRingHom_apply D.hY, ← substActionRingHom_apply D.hY,
          substAction_C D.hY]
      have hMx : M.mulVec x = 0 := by
        rw [hx, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hkey (u l) (wl l) (hwl l), smul_zero]
      have hex : e - x = fun i => Y τ (z i - s i) := by
        funext i
        rw [Pi.sub_apply, substActionRingHom_apply D.hY, map_sub, ← substActionRingHom_apply D.hY,
          ← substActionRingHom_apply D.hY, hez]
      have hdm : ∀ i, z i - s i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
        Subring.sub_mem _ (hzm i) (hsm i)
      have hexm : ∀ i, (e - x) i ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
        intro i
        rw [hex]
        exact (gaussNorm_substAction_le D.hY hr0 hr1 τ _ (hdm i)).1
      have hvn : vectorGaussNorm r (e - x) ≤ ε := by
        rw [hex]
        refine vectorGaussNorm_le_of_forall_le₂ hε.le fun i => ?_
        refine (gaussNorm_substAction_le D.hY hr0 hr1 τ _ (hdm i)).2.trans ?_
        refine le_trans ?_ hlt.le
        exact polyradiusGaussNorm_le_vectorGaussNorm₂ (fun i => z i - s i) i
      have hMe : M.mulVec e = M.mulVec (e - x) := by
        rw [Matrix.mulVec_sub, hMx, sub_zero]
      rw [hMe]
      have hb := vectorGaussNorm_mulVec_le hr0 M B hB0 hMm hBM (e - x) hexm
      exact hb.2.trans (mul_le_mul_of_nonneg_left hvn hB0)
    have hzero : vectorGaussNorm r (M.mulVec e) ≤ 0 := by
      by_contra hc
      push Not at hc
      set a' := vectorGaussNorm r (M.mulVec e)
      have h := hsmall (a' / (2 * (B + 1))) (div_pos hc (by linarith))
      have : B * (a' / (2 * (B + 1))) < a' := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    funext i
    exact eq_zero_of_polyradiusGaussNorm_nonpos₃ hr0 (hMem i) ((polyradiusGaussNorm_le_vectorGaussNorm₂ (M.mulVec e) i).trans hzero)
  have hM0 : M = 0 := by
    ext i j
    have := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at this
    rw [this]
    rfl
  rw [hM] at hM0
  exact sub_eq_zero.mp hM0


end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
