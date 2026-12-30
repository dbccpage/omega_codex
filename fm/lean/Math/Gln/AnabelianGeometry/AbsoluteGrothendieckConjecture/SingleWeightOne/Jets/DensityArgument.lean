import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.GenericStep

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Pi

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {R : ℕ} {ι : Type} {r : ℝ}
  (π : (Fin R → S.PS) → ι → ℂ_[p])
  (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → π (v + v') = π v + π v')
  (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)

include hadd in
theorem map_sub_of_mem_tateAlgebra_vec (v v' : Fin R → S.PS) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) : π (v - v') = π v - π v' := by
  have h := hadd (v - v') v' (fun i => sub_mem (hv i) (hv' i)) hv'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

include hsmul in
theorem map_zero_tateAlgebra_vec : π 0 = 0 := by
  have h := hsmul 0 0 (fun _ => zero_mem _)
  rw [zero_smul] at h
  rw [← h]
  congr 1
  funext i
  simp

include hadd hsmul in
theorem map_sum_C_mul_eq_sum_smul {κ : Type*} (s : Finset κ) (a : κ → ℂ_[p]) (u : κ → Fin R → S.PS)
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) :
    π (fun i => ∑ l ∈ s, MvPowerSeries.C (a l) * u l i) = ∑ l ∈ s, a l • π (u l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact map_zero_tateAlgebra_vec π hsmul
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    have e : (fun i => MvPowerSeries.C (a l) * u l i + ∑ x ∈ s, MvPowerSeries.C (a x) * u x i) =
        (fun i => MvPowerSeries.C (a l) * u l i) + fun i => ∑ x ∈ s, MvPowerSeries.C (a x) * u x i :=
      rfl
    rw [e, hadd _ _ (fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hu l i))
      (fun i => Subring.sum_mem _ fun x _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hu x i)), hsmul _ _ (hu l), ih]

end Pi

theorem jet_gen₂ {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)
    (hι : ∀ a, S.ι a = (rankOneBaseCp p).ι a) (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    {R : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {r C : ℝ}
    {H Hz : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS}
    {T : Matrix (Fin R) (Fin R) S.PS} (π : (Fin R → S.PS) → ι → ℂ_[p])
    (W : padicInertiaSubgroup p → (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p])) (Th : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (ι → ℂ_[p]))
    {N : ℕ} (M : Fin N → Fin R → S.PS) (w : Fin N → ℕ)
    (hHz : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → π (v + v') = π v + π v')
    (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)
    (hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v)
    (hact : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, cocycleTwistedAction₂ Y U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      π (cocycleTwistedAction₂ Y U σ v) = W σ fun j => σ • π v j)
    (hTh : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      π (fun i => Y.sF * Y.ds (v i) + (T *ᵥ v) i) = Th (π v))
    (hM : ∀ l i, M l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hMeig : ∀ σ ∈ Hz, ∀ l, W σ (fun j => σ • π (M l) j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • π (M l))
    (hspan : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      π v ∈ Submodule.span ℂ_[p] (Set.range fun l => π (M l)))
    (hPin : isSenOperatorAtRadius₃ Y r H U T) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin N),
      LinearIndependent ℂ_[p] (fun t => π (M (a t))) ∧
      (∀ t, Th (π (M (a t))) = (w (a t) : ℂ_[p]) • π (M (a t))) ∧
      ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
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
  have hspan' : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∃ c : κ → ℂ_[p], π v = ∑ t, c t • e t := by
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
  have hkill : ∀ v w, hasTwistedActionDerivative Y r H U v w → (Th - Dg) (π v) = 0 := by
    intro v w hD
    have hv := hD.1
    have hw := hD.2.1
    have heigv := jet_eig Y hι hD0 hHz hadd hsmul hbd hact e wt Linv hL heig hspan' hD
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
  have hall : ∀ v0, (∀ i, v0 i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → Δ (π v0) = 0 := by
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
    have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun l => (hwu l).1
    have hS : ∀ i, (∑ l, MvPowerSeries.C (b l) * u l i) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      fun i => Subring.sum_mem _ fun l _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hum l i)
    have hdiff : ∀ i, v0 i - ∑ l, MvPowerSeries.C (b l) * u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      fun i => sub_mem (hv0 i) (hS i)
    have hπ : π (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) =
        π v0 - ∑ l, b l • π (u l) := by
      have e1 : (fun i => v0 i - ∑ l, MvPowerSeries.C (b l) * u l i) =
          v0 - fun i => ∑ l, MvPowerSeries.C (b l) * u l i := rfl
      rw [e1, map_sub_of_mem_tateAlgebra_vec π hadd _ _ hv0 hS, map_sum_C_mul_eq_sum_smul π hadd hsmul Finset.univ b u hum]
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

end AbsoluteGrothendieck.MultivariableSenOperator.J
