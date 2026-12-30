import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GenericStepLemmas

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology
  Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_coe_inertiaCyclotomicCharVal_one :
    Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (𝓝 1) (𝓝 1) := by
  have hcont : Continuous fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) :=
    (rankOneBaseCp p).ι_cont.comp (rankOneBaseCp p).chi_cont
  have h1 : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p)) = 1 := by
    simp [inertiaCyclotomicCharVal]
  simpa [h1] using hcont.tendsto 1

theorem norm_coe_inertiaCyclotomicCharVal (σ : padicInertiaSubgroup p) : ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)‖ = 1 := by
  rw [AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.isUnit_iff.1 (inertiaCyclotomicChar p σ).isUnit

theorem coe_inertiaCyclotomicCharVal_ne_one (σ : padicInertiaSubgroup p) (h : inertiaCyclotomicCharVal p σ ≠ 1) : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 1 := by
  intro h'
  apply h
  apply AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.injective_rankOneBaseCp_iota p
  rw [h', map_one]

theorem differenceQuotient_geom_sum_identity (a q s d e : ℂ_[p]) (k : ℕ) (ha : a ≠ 1) (hq : q = (a - 1)⁻¹) :
    a ^ k * (q * (s - d) - (e - k * d)) =
      (q * (a ^ k * s - d) - e) + (1 - a ^ k) * e -
        ((∑ j ∈ Finset.range k, a ^ j) - a ^ k * k) * d := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hg : (∑ j ∈ Finset.range k, a ^ j) = q * (a ^ k - 1) := by
    rw [geom_sum_eq ha, hq, div_eq_inv_mul]
  rw [hg]
  ring

section Eig

variable (hp3 : 3 ≤ p) {R : ℕ} {N : Type} [Fintype N] [DecidableEq N] {r C : ℝ}
  {H Hz : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
  {π : (Fin R → (rankOneBaseCp p).PS) → N → ℂ_[p]} {W : padicInertiaSubgroup p → Matrix N N ℂ_[p]}
  {g : Matrix N N ℂ_[p]} {k : N → ℕ}

theorem eigenvalue_equation_of_hodgeTate (hD0 : diffQuotientLimitZero p) (hHz : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) → π (v + v') = π v + π v')
    (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)
    (hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v)
    (hact : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      (∀ i, senSemilinearAction p hp3 U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      π (senSemilinearAction p hp3 U σ v) = W σ *ᵥ fun j => σ • π v j)
    (hg : IsUnit g) (hHT : ∀ σ ∈ Hz, W σ * g.map (fun x => σ • x) =
      g * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i))
    {v w : Fin R → (rankOneBaseCp p).PS} (hD : hasSenDerivative₂ p hp3 r H U v w) :
    ∀ i, (g⁻¹ *ᵥ π w) i = (k i : ℂ_[p]) * (g⁻¹ *ᵥ π v) i := by
  obtain ⟨hv, hw, Hv, hHvo, _hHvH, hfix, hlim⟩ := hD
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  set Hc : Subgroup (padicInertiaSubgroup p) := Hv ⊓ Hz with hHc
  have hHco : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [hHc, Subgroup.coe_inf]; exact hHvo.inter hHz
  set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hS
  set c := π v with hcdef
  set d := g⁻¹ *ᵥ c with hddef
  set e := g⁻¹ *ᵥ π w with hedef
  have hcg : c = g *ᵥ d := by
    rw [hddef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have hDd : ∀ σ ∈ Hz, g⁻¹ *ᵥ π (senSemilinearAction p hp3 U σ v) =
      Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i) *ᵥ (fun j => σ • d j) := by
    intro σ hσ
    rw [(hact σ hσ v hv).2]
    have h1 : (fun j => σ • c j) = g.map (fun x => σ • x) *ᵥ (fun j => σ • d j) := by
      rw [hcg]; exact inertia_smul_mulVec σ g d
    have h2 : W σ *ᵥ (g.map (fun x => σ • x) *ᵥ (fun j => σ • d j)) =
        (g * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i)) *ᵥ (fun j => σ • d j) := by
      rw [Matrix.mulVec_mulVec, hHT σ hσ]
    rw [h1, h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd,
      Matrix.one_mul]
  have hdfix : ∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → ∀ i, σ • d i = d i := by
    intro σ hσ h1 i
    have h := hDd σ hσ.2
    rw [hfix σ hσ.1 h1] at h
    have hdiag : Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i) = 1 := by
      rw [h1, map_one]
      simp
    rw [hdiag, Matrix.one_mulVec] at h
    exact (congrFun h i).symm
  have hlimF : Tendsto (fun σ => vectorGaussNorm r (fun i =>
      MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v i - v i) - w i))
      (𝓝[S] 1) (𝓝 0) :=
    hlim.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩)
  have hev : ∀ᶠ σ in 𝓝[S] (1 : padicInertiaSubgroup p), σ ∈ S := self_mem_nhdsWithin
  have hX : ∀ i, Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i * σ • d i - d i) - e i‖) (𝓝[S] 1) (𝓝 0) := by
    intro i
    set K := ∑ j, ‖g⁻¹ i j‖ with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hT0 : Tendsto (fun σ => K * (max C 0 * vectorGaussNorm r (fun i =>
        MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v i - v i) - w i)))
        (𝓝[S] 1) (𝓝 0) := by
      simpa using (hlimF.const_mul (max C 0)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT0
    filter_upwards [hev] with σ hσ
    set q := ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with hq
    have hmA := (hact σ hσ.1.2 v hv).1
    have hmAv : ∀ i, senSemilinearAction p hp3 U σ v i - v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
      fun i => sub_mem (hmA i) (hv i)
    have hmQ : ∀ i, MvPowerSeries.C q * (senSemilinearAction p hp3 U σ v i - v i) ∈
        tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
      fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hmAv i)
    have hπD : π (fun i => MvPowerSeries.C q * (senSemilinearAction p hp3 U σ v i - v i) - w i) =
        q • (π (senSemilinearAction p hp3 U σ v) - c) - π w := by
      have e1 : (fun i => MvPowerSeries.C q * (senSemilinearAction p hp3 U σ v i - v i) - w i) =
          (fun i => MvPowerSeries.C q * (senSemilinearAction p hp3 U σ v i - v i)) - w := rfl
      have hs := hsmul q (senSemilinearAction p hp3 U σ v - v) hmAv
      simp only [Pi.sub_apply] at hs
      rw [e1, tateAlgebra_quotientMap_sub π hadd _ _ hmQ hw, hs, tateAlgebra_quotientMap_sub π hadd _ _ hmA hv]
    have hgD : g⁻¹ *ᵥ π (fun i => MvPowerSeries.C q * (senSemilinearAction p hp3 U σ v i - v i) - w i) =
        q • (Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i) *ᵥ
          (fun j => σ • d j) - d) - e := by
      rw [hπD, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, hDd σ hσ.1.2]
    have hcomp := congrFun hgD i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine (norm_mulVec_le_sum_norm_mul₂ _ _ _ (fun j => (hbd _ (fun i => sub_mem (hmQ i) (hw i)) j)) i).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.iSup_nonneg fun _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a)
  intro i
  have ha := (tendsto_coe_inertiaCyclotomicCharVal_one (p := p)).mono_left (nhdsWithin_le_nhds (s := S))
  have hsum : Tendsto (fun σ : padicInertiaSubgroup p => ∑ j ∈ Finset.range (k i),
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) (𝓝[S] 1) (𝓝 (k i : ℂ_[p])) := by
    have := tendsto_finset_sum (Finset.range (k i)) fun j _ => ha.pow j
    simpa using this
  have hY : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i *
      (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • d i - d i) - (e i - k i * d i)))
      (𝓝[S] 1) (𝓝 0) := by
    have hX0 := tendsto_zero_iff_norm_tendsto_zero.2 (hX i)
    have hlim2 : Tendsto (fun σ : padicInertiaSubgroup p =>
        (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i * σ • d i - d i) - e i) +
        (1 - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i) * e i -
        ((∑ j ∈ Finset.range (k i), (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) -
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i * k i) * d i) (𝓝[S] 1) (𝓝 0) := by
      have h1 := (hX0.add (((tendsto_const_nhds (x := (1 : ℂ_[p]))).sub (ha.pow (k i))).mul
        (tendsto_const_nhds (x := e i)))).sub ((hsum.sub ((ha.pow (k i)).mul
          (tendsto_const_nhds (x := (k i : ℂ_[p]))))).mul (tendsto_const_nhds (x := d i)))
      simpa using h1
    refine hlim2.congr' ?_
    filter_upwards [hev] with σ hσ
    rw [differenceQuotient_geom_sum_identity _ _ _ _ _ (k i) (coe_inertiaCyclotomicCharVal_ne_one σ hσ.2) (by rw [map_sub, map_one])]
  have hY' : Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • d i - d i) -
      (e i - k i * d i)‖) (𝓝[S] 1) (𝓝 0) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hY)
    refine this.congr fun σ => ?_
    rw [norm_mul, norm_pow, norm_coe_inertiaCyclotomicCharVal, one_pow, one_mul]
  have h0 := hD0 Hc (d i) (e i - k i * d i) hHco (fun σ hσ h1 => hdfix σ hσ h1 i) hY'
  exact sub_eq_zero.1 h0

end Eig

end

end AbsoluteGrothendieck.SenDataFromTilt.J
