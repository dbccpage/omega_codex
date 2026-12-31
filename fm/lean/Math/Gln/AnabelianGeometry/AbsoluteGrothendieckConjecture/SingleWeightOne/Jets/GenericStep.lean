import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Coord

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_linearMap_apply_le_sum_norm_mul (f : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (κ → ℂ_[p])) (y : ι → ℂ_[p]) (B : ℝ)
    (hB : ∀ i, ‖y i‖ ≤ B) (t : κ) :
    ‖f y t‖ ≤ (∑ i, ‖f (fun j => if i = j then 1 else 0) t‖) * B := by
  have e : f y t = ∑ i, y i * f (fun j => if i = j then 1 else 0) t := by
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)

theorem inertia_smul_sum_smul_apply [Fintype κ] (σ : padicInertiaSubgroup p) (c : κ → ℂ_[p]) (e : κ → ι → ℂ_[p]) :
    (fun j => σ • (∑ t, c t • e t) j) = ∑ t, (σ • c t) • fun j => σ • e t j := by
  funext j
  rw [Finset.sum_apply, Finset.sum_apply]
  show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ t, (c t • e t) j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

end Coord

section Eig

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)
  {R : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {r C : ℝ}
  {H Hz : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS}
  {π : (Fin R → S.PS) → ι → ℂ_[p]} {W : padicInertiaSubgroup p → (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p])}

theorem jet_eig (hι : ∀ a, S.ι a = (rankOneBaseCp p).ι a) (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    (hHz : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → π (v + v') = π v + π v')
    (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)
    (hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v)
    (hact : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, cocycleTwistedAction₂ Y U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      π (cocycleTwistedAction₂ Y U σ v) = W σ fun j => σ • π v j)
    (e : κ → ι → ℂ_[p]) (wt : κ → ℕ) (Linv : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (κ → ℂ_[p]))
    (hL : ∀ c, Linv (∑ t, c t • e t) = c)
    (heig : ∀ σ ∈ Hz, ∀ t, W σ (fun j => σ • e t j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t) • e t)
    (hspan : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∃ c : κ → ℂ_[p], π v = ∑ t, c t • e t)
    {v w : Fin R → S.PS} (hD : hasTwistedActionDerivative Y r H U v w) :
    ∀ t, Linv (π w) t = (wt t : ℂ_[p]) * Linv (π v) t := by
  obtain ⟨hv, hw, Hv, hHvo, _hHvH, hfix, hlim⟩ := hD
  simp only [hι] at hlim
  set Hc : Subgroup (padicInertiaSubgroup p) := Hv ⊓ Hz with hHc
  have hHco : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [hHc, Subgroup.coe_inf]; exact hHvo.inter hHz
  set Sset : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hSset
  obtain ⟨c0, hc0⟩ := hspan v hv
  set d := Linv (π v) with hddef
  have hdc : d = c0 := by rw [hddef, hc0, hL]
  set E := Linv (π w) with hEdef
  have hDd : ∀ σ ∈ Hz, Linv (π (cocycleTwistedAction₂ Y U σ v)) =
      fun t => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • d t := by
    intro σ hσ
    rw [(hact σ hσ v hv).2, hc0, inertia_smul_sum_smul_apply, map_sum]
    have e1 : ∑ t, W σ ((σ • c0 t) • fun j => σ • e t j) =
        ∑ t, ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • c0 t) • e t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, heig σ hσ t, smul_smul, mul_comm]
    rw [e1, hL, hdc]
  have hdfix : ∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → ∀ t, σ • d t = d t := by
    intro σ hσ h1 t
    have h := hDd σ hσ.2
    rw [hfix σ hσ.1 h1, ← hddef, h1, map_one] at h
    have := congrFun h t
    simp only [one_pow, one_mul] at this
    exact this.symm
  have hlimF : Tendsto (fun σ => vectorGaussNorm r (fun i =>
      MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U σ v i - v i) - w i))
      (𝓝[Sset] 1) (𝓝 0) :=
    hlim.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩)
  have hev : ∀ᶠ σ in 𝓝[Sset] (1 : padicInertiaSubgroup p), σ ∈ Sset := self_mem_nhdsWithin
  have hX : ∀ t, Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • d t - d t) - E t‖) (𝓝[Sset] 1) (𝓝 0) := by
    intro t
    set K := ∑ i, ‖Linv (fun j => if i = j then 1 else 0) t‖ with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hT0 : Tendsto (fun σ => K * (max C 0 * vectorGaussNorm r (fun i =>
        MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U σ v i - v i) - w i)))
        (𝓝[Sset] 1) (𝓝 0) := by
      simpa using (hlimF.const_mul (max C 0)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT0
    filter_upwards [hev] with σ hσ
    set q := ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with hq
    have hmA := (hact σ hσ.1.2 v hv).1
    have hmAv : ∀ i, cocycleTwistedAction₂ Y U σ v i - v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      fun i => sub_mem (hmA i) (hv i)
    have hmQ : ∀ i, MvPowerSeries.C q * (cocycleTwistedAction₂ Y U σ v i - v i) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hmAv i)
    have hpsub : ∀ x x' : Fin R → S.PS, (∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
        (∀ i, x' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → π (x - x') = π x - π x' := by
      intro x x' hx hx'
      have h := hadd (x - x') x' (fun i => sub_mem (hx i) (hx' i)) hx'
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have hπD : π (fun i => MvPowerSeries.C q * (cocycleTwistedAction₂ Y U σ v i - v i) - w i) =
        q • (π (cocycleTwistedAction₂ Y U σ v) - π v) - π w := by
      have e1 : (fun i => MvPowerSeries.C q * (cocycleTwistedAction₂ Y U σ v i - v i) - w i) =
          (fun i => MvPowerSeries.C q * (cocycleTwistedAction₂ Y U σ v i - v i)) - w := rfl
      have hs := hsmul q (cocycleTwistedAction₂ Y U σ v - v) hmAv
      simp only [Pi.sub_apply] at hs
      rw [e1, hpsub _ _ hmQ hw, hs, hpsub _ _ hmA hv]
    have hgD : Linv (π (fun i => MvPowerSeries.C q * (cocycleTwistedAction₂ Y U σ v i - v i) - w i)) =
        q • ((fun t => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • d t) - d) - E := by
      rw [hπD, map_sub, map_smul, map_sub, hDd σ hσ.1.2]
    have hcomp := congrFun hgD t
    rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine (norm_linearMap_apply_le_sum_norm_mul Linv _ _ (fun j => (hbd _ (fun i => sub_mem (hmQ i) (hw i)) j)) t).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.iSup_nonneg fun _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a)
  intro t
  have ha := (AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one (p := p)).mono_left (nhdsWithin_le_nhds (s := Sset))
  have hsum : Tendsto (fun σ : padicInertiaSubgroup p => ∑ j ∈ Finset.range (wt t),
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) (𝓝[Sset] 1) (𝓝 (wt t : ℂ_[p])) := by
    have := tendsto_finset_sum (Finset.range (wt t)) fun j _ => ha.pow j
    simpa using this
  have hY : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t *
      (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • d t - d t) - (E t - wt t * d t)))
      (𝓝[Sset] 1) (𝓝 0) := by
    have hX0 := tendsto_zero_iff_norm_tendsto_zero.2 (hX t)
    have hlim2 : Tendsto (fun σ : padicInertiaSubgroup p =>
        (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • d t - d t) - E t) +
        (1 - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t) * E t -
        ((∑ j ∈ Finset.range (wt t), (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) -
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * wt t) * d t) (𝓝[Sset] 1) (𝓝 0) := by
      have h1 := (hX0.add (((tendsto_const_nhds (x := (1 : ℂ_[p]))).sub (ha.pow (wt t))).mul
        (tendsto_const_nhds (x := E t)))).sub ((hsum.sub ((ha.pow (wt t)).mul
          (tendsto_const_nhds (x := (wt t : ℂ_[p]))))).mul (tendsto_const_nhds (x := d t)))
      simpa using h1
    refine hlim2.congr' ?_
    filter_upwards [hev] with σ hσ
    rw [AbsoluteGrothendieck.SenDataFromTilt.J.differenceQuotient_geom_sum_identity _ _ _ _ _ (wt t) (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ.2)
      (by rw [map_sub, map_one])]
  have hY' : Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (σ • d t - d t) - (E t - wt t * d t)‖) (𝓝[Sset] 1) (𝓝 0) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hY)
    refine this.congr fun σ => ?_
    rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenDataFromTilt.J.norm_coe_inertiaCyclotomicCharVal, one_pow, one_mul]
  have h0 := hD0 Hc (d t) (E t - wt t * d t) hHco (fun σ hσ h1 => hdfix σ hσ h1 t) hY'
  exact sub_eq_zero.1 h0

end Eig

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
