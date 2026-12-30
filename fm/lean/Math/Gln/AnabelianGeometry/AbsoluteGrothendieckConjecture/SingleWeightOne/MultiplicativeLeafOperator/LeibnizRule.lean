import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivationUniqueness

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

section Vn

variable {r : ℝ}

theorem vectorGaussNorm_nonneg₂ (w : Fin R → MvPowerSeries (Fin g) ℂ_[p]) : 0 ≤ vectorGaussNorm r w :=
  Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _

theorem polyradiusGaussNorm_le_vectorGaussNorm₂ (w : Fin R → MvPowerSeries (Fin g) ℂ_[p]) (i : Fin R) :
    polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ vectorGaussNorm r w := by
  unfold vectorGaussNorm
  exact le_ciSup (Set.finite_range (fun i => polyradiusGaussNorm (fun _ : Fin g => r) (w i))).bddAbove i

theorem vectorGaussNorm_le_of_forall_le₂ {w : Fin R → MvPowerSeries (Fin g) ℂ_[p]} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ b) : vectorGaussNorm r w ≤ b :=
  Real.iSup_le h hb

theorem vectorGaussNorm_fin_one (f : MvPowerSeries (Fin g) ℂ_[p]) :
    vectorGaussNorm r (fun _ : Fin 1 => f) = polyradiusGaussNorm (fun _ : Fin g => r) f := by
  unfold vectorGaussNorm
  exact ciSup_const

theorem gaussNorm_equalRadius_mul (hr : 0 < r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f * f') =
      polyradiusGaussNorm (fun _ : Fin g => r) f * polyradiusGaussNorm (fun _ : Fin g => r) f' :=
  polyradiusGaussNorm_mul (fun _ => hr) hf hf'

theorem gaussNorm_equalRadius_add_le_max (hr : 0 < r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f + f') ≤
      max (polyradiusGaussNorm (fun _ : Fin g => r) f) (polyradiusGaussNorm (fun _ : Fin g => r) f') :=
  polyradiusGaussNorm_add_le_max (fun _ => hr) hf hf'

theorem gaussNorm_equalRadius_C (a : ℂ_[p]) :
    polyradiusGaussNorm (fun _ : Fin g => r) (C a : MvPowerSeries (Fin g) ℂ_[p]) = ‖a‖ :=
  polyradiusGaussNorm_C _ a

theorem C_mem_tateAlgebraEqualRadius₄ (a : ℂ_[p]) : (C a : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  MvPowerSeries.isRestricted_C _ a

end Vn

section Leib

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

theorem leaf_derivative_leibniz_rule {r : ℝ} (hr : 0 < r) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS)
    (hmul : ∀ σ f f', Y.act σ (f * f') = Y.act σ f * Y.act σ f')
    (h1 : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r, Y.act σ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∀ i, cocycleTwistedAction₂ Y U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0))
    (hχne : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → S.ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0)
    {f f' : S.PS} {v v' : Fin R → S.PS}
    (hf : hasTwistedActionDerivative Y r H (fun _ => (1 : Matrix (Fin 1) (Fin 1) S.PS)) (fun _ => f) (fun _ => f'))
    (hv : hasTwistedActionDerivative Y r H U v v') :
    hasTwistedActionDerivative Y r H U (fun i => f * v i) (fun i => f' * v i + f * v' i) := by
  obtain ⟨hfT, hf'T, Hf, hHfo, hHf, hfx, hft⟩ := hf
  obtain ⟨hvT, hv'T, Hv, hHvo, hHv, hvx, hvt⟩ := hv
  set T := tateAlgebraEqualRadius ℂ_[p] S.g r with hTdef
  have hfT0 : f ∈ T := hfT 0
  have hf'T0 : f' ∈ T := hf'T 0
  have hact1 : ∀ σ, cocycleTwistedAction₂ Y (fun _ => (1 : Matrix (Fin 1) (Fin 1) S.PS)) σ (fun _ => f) =
      fun _ => Y.act σ f := by
    intro σ; unfold cocycleTwistedAction₂; rw [Matrix.one_mulVec]
  have hprod : ∀ σ, cocycleTwistedAction₂ Y U σ (fun i => f * v i) = fun i => Y.act σ f * cocycleTwistedAction₂ Y U σ v i := by
    intro σ
    unfold cocycleTwistedAction₂
    simp only [hmul]
    funext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨fun i => T.mul_mem hfT0 (hvT i),
    fun i => T.add_mem (T.mul_mem hf'T0 (hvT i)) (T.mul_mem hfT0 (hv'T i)),
    Hf ⊓ Hv, hHfo.inter hHvo, inf_le_left.trans hHf, ?_, ?_⟩
  · intro σ hσ hχ1
    rw [hprod σ, hvx σ (Subgroup.mem_inf.1 hσ).2 hχ1]
    have := congrFun (hfx σ (Subgroup.mem_inf.1 hσ).1 hχ1) 0
    rw [hact1 σ] at this
    simp only at this
    funext i
    rw [this]
  set F : Filter (padicInertiaSubgroup p) := 𝓝[{σ | σ ∈ Hf ⊓ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 with hFdef
  have hFf : F ≤ 𝓝[{σ | σ ∈ Hf ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 :=
    nhdsWithin_mono _ fun σ hσ => ⟨(Subgroup.mem_inf.1 hσ.1).1, hσ.2⟩
  have hFv : F ≤ 𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 :=
    nhdsWithin_mono _ fun σ hσ => ⟨(Subgroup.mem_inf.1 hσ.1).2, hσ.2⟩
  set a : padicInertiaSubgroup p → S.PS := fun σ => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with ha
  set b : padicInertiaSubgroup p → S.PS := fun σ => C (S.ι (inertiaCyclotomicCharVal p σ - 1)) with hb
  set Fs : padicInertiaSubgroup p → S.PS := fun σ => a σ * (Y.act σ f - f) - f' with hFs
  set Vs : padicInertiaSubgroup p → Fin R → S.PS := fun σ i => a σ * (cocycleTwistedAction₂ Y U σ v i - v i) - v' i with hVs
  have hA : Tendsto (fun σ => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) (Fs σ)) F (𝓝 0) := by
    refine (hft.mono_left hFf).congr fun σ => ?_
    rw [hact1 σ, vectorGaussNorm_fin_one]
  have hW : Tendsto (fun σ => vectorGaussNorm r (Vs σ)) F (𝓝 0) := hvt.mono_left hFv
  have hχF : Tendsto (fun σ : padicInertiaSubgroup p => ‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖) F (𝓝 0) :=
    hχ.mono_left nhdsWithin_le_nhds
  set B : padicInertiaSubgroup p → ℝ := fun σ =>
    max (max (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) (Fs σ) * max (vectorGaussNorm r v) (‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖ *
        max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) f' * (‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖ * max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v'))))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) f * vectorGaussNorm r (Vs σ)) with hB
  have hBt : Tendsto B F (𝓝 0) := by
    have key : Tendsto B F (𝓝 (max (max (0 * max (vectorGaussNorm r v) (0 * max 0 (vectorGaussNorm r v')))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) f' * (0 * max 0 (vectorGaussNorm r v'))))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) f * 0))) :=
      ((hA.mul (tendsto_const_nhds.max (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul hW)
    simpa using key
  have hev : ∀ᶠ σ in F, inertiaCyclotomicCharVal p σ ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hσ.2
  refine squeeze_zero' (Filter.Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hBt
  filter_upwards [hev] with σ hσ
  have hbne := hχne σ hσ
  have hba : b σ * a σ = 1 := by
    rw [hb, ha, ← map_mul, mul_inv_cancel₀ hbne, map_one]
  have hsf : Y.act σ f ∈ T := h1 σ f hfT0
  have hρv : ∀ i, cocycleTwistedAction₂ Y U σ v i ∈ T := hU σ v hvT
  have haT : a σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hbT : b σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hFsT : Fs σ ∈ T := T.sub_mem (T.mul_mem haT (T.sub_mem hsf hfT0)) hf'T0
  have hVsT : ∀ i, Vs σ i ∈ T := fun i =>
    T.sub_mem (T.mul_mem haT (T.sub_mem (hρv i) (hvT i))) (hv'T i)
  have hrv : ∀ i, cocycleTwistedAction₂ Y U σ v i - v i = b σ * (Vs σ i + v' i) := by
    intro i
    rw [hVs]
    simp only
    rw [sub_add_cancel, ← mul_assoc, hba, one_mul]
  have hgb : polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) (b σ) = ‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖ := gaussNorm_equalRadius_C _
  have hVv : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) (Vs σ i + v' i) ≤ max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v') := fun i =>
    (gaussNorm_equalRadius_add_le_max hr (hVsT i) (hv'T i)).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i))
  have hρb : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin S.g => r) (cocycleTwistedAction₂ Y U σ v i) ≤ max (vectorGaussNorm r v) (‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖ *
      max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')) := by
    intro i
    have e : cocycleTwistedAction₂ Y U σ v i = v i + b σ * (Vs σ i + v' i) := by rw [← hrv i]; ring
    rw [e]
    refine (gaussNorm_equalRadius_add_le_max hr (hvT i) (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i)))).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) ?_)
    rw [gaussNorm_equalRadius_mul hr hbT (T.add_mem (hVsT i) (hv'T i)), hgb]
    exact mul_le_mul_of_nonneg_left (hVv i) (norm_nonneg _)
  refine vectorGaussNorm_le_of_forall_le₂ (le_trans (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₂ _))
    (le_max_right _ _)) fun i => ?_
  have e : C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U σ (fun i => f * v i) i - f * v i) -
      (f' * v i + f * v' i) =
      Fs σ * cocycleTwistedAction₂ Y U σ v i + f' * (b σ * (Vs σ i + v' i)) + f * Vs σ i := by
    rw [hprod σ, ← hrv i, hFs, hVs]
    simp only [ha]
    ring
  rw [e]
  have hx1 : Fs σ * cocycleTwistedAction₂ Y U σ v i ∈ T := T.mul_mem hFsT (hρv i)
  have hx2 : f' * (b σ * (Vs σ i + v' i)) ∈ T :=
    T.mul_mem hf'T0 (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i)))
  have hx3 : f * Vs σ i ∈ T := T.mul_mem hfT0 (hVsT i)
  refine (gaussNorm_equalRadius_add_le_max hr (T.add_mem hx1 hx2) hx3).trans (max_le_max ?_ ?_)
  · refine (gaussNorm_equalRadius_add_le_max hr hx1 hx2).trans (max_le_max ?_ ?_)
    · rw [gaussNorm_equalRadius_mul hr hFsT (hρv i)]
      exact mul_le_mul_of_nonneg_left (hρb i) (polyradiusGaussNorm_nonneg _ _)
    · rw [gaussNorm_equalRadius_mul hr hf'T0 (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i))),
        gaussNorm_equalRadius_mul hr hbT (T.add_mem (hVsT i) (hv'T i)), hgb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVv i) (norm_nonneg _))
        (polyradiusGaussNorm_nonneg _ _)
  · rw [gaussNorm_equalRadius_mul hr hfT0 (hVsT i)]
    exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)

end Leib

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
