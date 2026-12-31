import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.DensityArgument

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Eig

variable {dd ee : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p (dd + 1 + ee) ≃ₗ[ℚ_[p]] padicRationalSpace p (dd + 1 + ee)))
  {R : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {r C : ℝ}
  {H Hz : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dd + 1 + ee))}
  {π : (Fin R → padicComplexPowerSeries p (dd + 1 + ee)) → ι → ℂ_[p]} {W : padicInertiaSubgroup p → (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p])}

theorem a_eig (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    (hHz : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → π (v + v') = π v + π v')
    (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)
    (hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v)
    (hact : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, inertiaTwistedVectorAction p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) ∧
      π (inertiaTwistedVectorAction p act U σ v) = W σ fun j => σ • π v j)
    (e : κ → ι → ℂ_[p]) (wt : κ → ℕ) (Linv : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (κ → ℂ_[p]))
    (hL : ∀ c, Linv (∑ t, c t • e t) = c)
    (heig : ∀ σ ∈ Hz, ∀ t, W σ (fun j => σ • e t j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t) • e t)
    (hspan : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → ∃ c : κ → ℂ_[p], π v = ∑ t, c t • e t)
    {v w : Fin R → padicComplexPowerSeries p (dd + 1 + ee)} (hD : hasSenDerivativePowerSeries p act r H U v w) :
    ∀ t, Linv (π w) t = (wt t : ℂ_[p]) * Linv (π v) t := by
  obtain ⟨hv, hw, Hv, hHvo, _hHvH, hfix, hlim⟩ := hD
  set Hc : Subgroup (padicInertiaSubgroup p) := Hv ⊓ Hz with hHc
  have hHco : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [hHc, Subgroup.coe_inf]; exact hHvo.inter hHz
  set Sset : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hSset
  obtain ⟨c0, hc0⟩ := hspan v hv
  set d := Linv (π v) with hddef
  have hdc : d = c0 := by rw [hddef, hc0, hL]
  set E := Linv (π w) with hEdef
  have hDd : ∀ σ ∈ Hz, Linv (π (inertiaTwistedVectorAction p act U σ v)) =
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
      MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (inertiaTwistedVectorAction p act U σ v i - v i) - w i))
      (𝓝[Sset] 1) (𝓝 0) :=
    hlim.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩)
  have hev : ∀ᶠ σ in 𝓝[Sset] (1 : padicInertiaSubgroup p), σ ∈ Sset := self_mem_nhdsWithin
  have hX : ∀ t, Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t * σ • d t - d t) - E t‖) (𝓝[Sset] 1) (𝓝 0) := by
    intro t
    set K := ∑ i, ‖Linv (fun j => if i = j then 1 else 0) t‖ with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hT0 : Tendsto (fun σ => K * (max C 0 * vectorGaussNorm r (fun i =>
        MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (inertiaTwistedVectorAction p act U σ v i - v i) - w i)))
        (𝓝[Sset] 1) (𝓝 0) := by
      simpa using (hlimF.const_mul (max C 0)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT0
    filter_upwards [hev] with σ hσ
    set q := ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with hq
    have hmA := (hact σ hσ.1.2 v hv).1
    have hmAv : ∀ i, inertiaTwistedVectorAction p act U σ v i - v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r :=
      fun i => sub_mem (hmA i) (hv i)
    have hmQ : ∀ i, MvPowerSeries.C q * (inertiaTwistedVectorAction p act U σ v i - v i) ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r :=
      fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hmAv i)
    have hpsub : ∀ x x' : Fin R → padicComplexPowerSeries p (dd + 1 + ee), (∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
        (∀ i, x' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → π (x - x') = π x - π x' := by
      intro x x' hx hx'
      have h := hadd (x - x') x' (fun i => sub_mem (hx i) (hx' i)) hx'
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have hπD : π (fun i => MvPowerSeries.C q * (inertiaTwistedVectorAction p act U σ v i - v i) - w i) =
        q • (π (inertiaTwistedVectorAction p act U σ v) - π v) - π w := by
      have e1 : (fun i => MvPowerSeries.C q * (inertiaTwistedVectorAction p act U σ v i - v i) - w i) =
          (fun i => MvPowerSeries.C q * (inertiaTwistedVectorAction p act U σ v i - v i)) - w := rfl
      have hs := hsmul q (inertiaTwistedVectorAction p act U σ v - v) hmAv
      simp only [Pi.sub_apply] at hs
      rw [e1, hpsub _ _ hmQ hw, hs, hpsub _ _ hmA hv]
    have hgD : Linv (π (fun i => MvPowerSeries.C q * (inertiaTwistedVectorAction p act U σ v i - v i) - w i)) =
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

section Pi

variable {dd ee : ℕ} {R : ℕ} {ι : Type} {r : ℝ}
  (π : (Fin R → padicComplexPowerSeries p (dd + 1 + ee)) → ι → ℂ_[p])
  (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → π (v + v') = π v + π v')
  (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)

include hadd in
theorem a_pi_sub (v v' : Fin R → padicComplexPowerSeries p (dd + 1 + ee)) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r)
    (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) : π (v - v') = π v - π v' := by
  have h := hadd (v - v') v' (fun i => sub_mem (hv i) (hv' i)) hv'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

include hsmul in
theorem a_pi_zero : π 0 = 0 := by
  have h := hsmul 0 0 (fun _ => zero_mem _)
  rw [zero_smul] at h
  rw [← h]
  congr 1
  funext i
  simp

include hadd hsmul in
theorem a_pi_sum {κ : Type*} (s : Finset κ) (a : κ → ℂ_[p]) (u : κ → Fin R → padicComplexPowerSeries p (dd + 1 + ee))
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) :
    π (fun i => ∑ l ∈ s, MvPowerSeries.C (a l) * u l i) = ∑ l ∈ s, a l • π (u l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact a_pi_zero π hsmul
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    have e : (fun i => MvPowerSeries.C (a l) * u l i + ∑ x ∈ s, MvPowerSeries.C (a x) * u x i) =
        (fun i => MvPowerSeries.C (a l) * u l i) + fun i => ∑ x ∈ s, MvPowerSeries.C (a x) * u x i :=
      rfl
    rw [e, hadd _ _ (fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hu l i))
      (fun i => Subring.sum_mem _ fun x _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hu x i)), hsmul _ _ (hu l), ih]

end Pi

theorem jet_a_gen {dd ee : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p (dd + 1 + ee) ≃ₗ[ℚ_[p]] padicRationalSpace p (dd + 1 + ee)))
    (c : Fin (dd + 1) → (padicRationalSpace p (dd + 1 + ee) →+ ℂ_[p])) (th : Fin (dd + 1) → padicComplexPowerSeries p (dd + 1 + ee))
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    {R : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {r C : ℝ}
    {H Hz : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dd + 1 + ee))}
    {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (dd + 1 + ee))} (π : (Fin R → padicComplexPowerSeries p (dd + 1 + ee)) → ι → ℂ_[p])
    (W : padicInertiaSubgroup p → (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p])) (Th : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p]))
    {N : ℕ} (M : Fin N → Fin R → padicComplexPowerSeries p (dd + 1 + ee)) (w : Fin N → ℕ)
    (hHz : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → π (v + v') = π v + π v')
    (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)
    (hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v)
    (hact : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, inertiaTwistedVectorAction p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) ∧
      π (inertiaTwistedVectorAction p act U σ v) = W σ fun j => σ • π v j)
    (hTh : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π (fun i => senDerivation₂ p dd ee c th (v i) + (T0 *ᵥ v) i) = Th (π v))
    (hM : ∀ l i, M l i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r)
    (hMeig : ∀ σ ∈ Hz, ∀ l, W σ (fun j => σ • π (M l) j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • π (M l))
    (hspan : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π v ∈ Submodule.span ℂ_[p] (Set.range fun l => π (M l)))
    (hPin : isSenOperatorPowerSeriesAtRadius p dd ee act c th r H U T0) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin N),
      LinearIndependent ℂ_[p] (fun t => π (M (a t))) ∧
      (∀ t, Th (π (M (a t))) = (w (a t) : ℂ_[p]) • π (M (a t))) ∧
      ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
        ∃ c : κ → ℂ_[p], π v = ∑ t, c t • π (M (a t)) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ : ∃ (κ : Type) (a : κ → Fin N), Function.Injective a ∧
      Submodule.span ℂ_[p] (Set.range ((fun l => π (M l)) ∘ a)) =
        Submodule.span ℂ_[p] (Set.range fun l => π (M l)) ∧
      LinearIndependent ℂ_[p] ((fun l => π (M l)) ∘ a) :=
    exists_linearIndependent' ℂ_[p] _
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set e : κ → ι → ℂ_[p] := fun t => π (M (a t)) with he
  have hli' : LinearIndependent ℂ_[p] e := hli
  have hspan' : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → ∃ c : κ → ℂ_[p], π v = ∑ t, c t • e t := by
    intro v hv
    have h := hspan v hv
    rw [← hsp] at h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h
    exact ⟨c, hc.symm⟩
  set Lc := Fintype.linearCombination ℂ_[p] e with hLc
  have hinj : Function.Injective Lc := hli'.fintypeLinearCombination_injective
  obtain ⟨Linv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective Lc (LinearMap.ker_eq_bot.2 hinj)
  have hL : ∀ c, Linv (∑ t, c t • e t) = c := fun c => by
    have := LinearMap.congr_fun hLinv c
    rwa [LinearMap.comp_apply, hLc, Fintype.linearCombination_apply] at this
  have heig : ∀ σ ∈ Hz, ∀ t, W σ (fun j => σ • e t j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w (a t)) • e t := fun σ hσ t => hMeig σ hσ (a t)
  set wt : κ → ℕ := fun t => w (a t) with hwt
  set Dg : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p]) :=
    (Fintype.linearCombination ℂ_[p] (fun t => (wt t : ℂ_[p]) • e t)).comp Linv with hDgdef
  have hDg : ∀ y, Dg y = ∑ t, Linv y t • ((wt t : ℂ_[p]) • e t) := fun y => by
    rw [hDgdef, LinearMap.comp_apply, Fintype.linearCombination_apply]
  have hkill : ∀ v w, hasSenDerivativePowerSeries p act r H U v w → (Th - Dg) (π v) = 0 := by
    intro v w hD
    have hv := hD.1
    have hw := hD.2.1
    have heigv := a_eig act hD0 hHz hadd hsmul hbd hact e wt Linv hL heig hspan' hD
    have hwv := hPin.1 v w hD
    have h1 : Th (π v) = π w := by rw [hwv, hTh v hv]
    obtain ⟨cw, hcw⟩ := hspan' w hw
    have hcw' : Linv (π w) = cw := by rw [hcw, hL]
    have h2 : Dg (π v) = π w := by
      rw [hDg, hcw]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul, mul_comm, ← heigv t, hcw']
    rw [LinearMap.sub_apply, h1, h2, sub_self]
  set Δ := Th - Dg with hΔ
  set Δm := LinearMap.toMatrix' Δ with hΔm
  have hΔapp : ∀ y, Δ y = Δm *ᵥ y := fun y => (LinearMap.toMatrix'_mulVec Δ y).symm
  have hall : ∀ v0, (∀ i, v0 i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → Δ (π v0) = 0 := by
    intro v0 hv0
    funext i
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set K := ∑ j, ‖Δm i j‖ with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
    set C' := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set δ := ε / ((K + 1) * (C' + 1)) with hδ
    have hδ0 : 0 < δ := div_pos hε (by positivity)
    obtain ⟨m, b, u, hu, hclose⟩ := hPin.2 v0 hv0 δ hδ0
    choose wu hwu using hu
    have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r := fun l => (hwu l).1
    have hS : ∀ i, (∑ l, MvPowerSeries.C (b l) * u l i) ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r :=
      fun i => Subring.sum_mem _ fun l _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hum l i)
    have hdiff : ∀ i, v0 i - ∑ l, MvPowerSeries.C (b l) * u l i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r :=
      fun i => sub_mem (hv0 i) (hS i)
    have hπ : π (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) =
        π v0 - ∑ l, b l • π (u l) := by
      have e1 : (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) =
          v0 - fun i => ∑ l, MvPowerSeries.C (b l) * u l i := rfl
      rw [e1, a_pi_sub π hadd _ _ hv0 hS, a_pi_sum π hadd hsmul Finset.univ b u hum]
    have hkey : Δ (π v0) = Δ (π (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i)) := by
      rw [hπ, map_sub, map_sum]
      have : ∑ l, Δ (b l • π (u l)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_smul, hkill _ _ (hwu l), smul_zero]
      rw [this, sub_zero]
    rw [hkey, hΔapp]
    have hb : ∀ j, ‖π (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) j‖ ≤ C' * δ := by
      intro j
      refine (hbd _ hdiff j).trans ?_
      have hvn : 0 ≤ vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) :=
        Real.iSup_nonneg fun _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
      calc C * vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i)
          ≤ C' * vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hvn
        _ ≤ C' * δ := mul_le_mul_of_nonneg_left hclose.le hC0
    refine (AbsoluteGrothendieck.SenDataFromTilt.J.norm_mulVec_le_sum_norm_mul₂ Δm _ _ hb i).trans ?_
    rw [← hK]
    calc K * (C' * δ) ≤ (K + 1) * (C' + 1) * δ := by
          have h1 : K * C' ≤ (K + 1) * (C' + 1) := by nlinarith
          nlinarith
      _ = ε := by rw [hδ]; field_simp
  refine ⟨κ, inferInstance, a, hli', ?_, hspan'⟩
  intro t
  have h := hall (M (a t)) (hM (a t))
  rw [hΔ, LinearMap.sub_apply, sub_eq_zero] at h
  have hsingle : e t = ∑ s, (Pi.single t (1 : ℂ_[p]) : κ → ℂ_[p]) s • e s := by
    rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same, one_smul]
    · intro s _ hs
      rw [Pi.single_eq_of_ne hs, zero_smul]
    · intro h; exact absurd (Finset.mem_univ t) h
  have hLe : Linv (e t) = Pi.single t 1 := by
    conv_lhs => rw [hsingle]
    exact hL _
  show Th (e t) = (wt t : ℂ_[p]) • e t
  rw [h, hDg, hLe, Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, zero_smul]
  · intro h; exact absurd (Finset.mem_univ t) h


end

end AbsoluteGrothendieck.GaussPointSenTheory.J
