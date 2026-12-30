import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DifferentiableVectors

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

theorem sF_mul_ds_mulVec (Y : leafFunctionData S L) (A : Matrix (Fin R) (Fin R) S.PS) (x : Fin R → S.PS) :
    (fun i => Y.sF * Y.ds (A.mulVec x i)) =
      (A.map (fun f => Y.sF * Y.ds f)).mulVec x + A.mulVec (fun i => Y.sF * Y.ds (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply]
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, add_comm]
  exact congrArg₂ (· + ·) (by rw [mul_left_comm, mul_comm (x k)])
    (mul_left_comm _ _ _)

theorem mulVec_mem_tateAlgebra_and_vectorGaussNorm_le {r : ℝ} (hr : 0 < r) (M : Matrix (Fin R) (Fin R) S.PS) (B : ℝ)
    (hB : 0 ≤ B) (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hMB : ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r) (M i j) ≤ B) (x : Fin R → S.PS)
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) :
    (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have happ : ∀ i, M.mulVec x i = ∑ j, M i j * x j := fun i => rfl
  have hm : ∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i => by
    rw [happ]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  refine ⟨hm, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun i => ?_⟩
  rw [happ]
  refine der_gauss_sum hr _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
    (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun j _ => ?_
  rw [gaussNorm_equalRadius_mul hr (hM i j) (hx j)]
  exact mul_le_mul (hMB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ x j) (polyradiusGaussNorm_nonneg _ _) hB

theorem eq_zero_of_polyradiusGaussNorm_nonpos₂ {r : ℝ} (hr0 : 0 < r) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) (h : polyradiusGaussNorm (fun _ : Fin S.g => r) f ≤ 0) : f = 0 :=
  (polyradiusGaussNorm_eq_zero_iff (fun _ => hr0) hf).1 (le_antisymm h (polyradiusGaussNorm_nonneg _ _))

theorem map_padicSeries_mem_tateAlgebra {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : padicIntMvPowerSeries p S.g) :
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨hr0, hr1⟩) (fun t => by
    rw [coeff_map]; exact AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one _)).1

theorem ds_mem_tateAlgebra {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (Y : leafFunctionData S L) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) : Y.ds f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
  have hdp := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] S.g).2.2.2.2.2.1 Y.gc Y.gc_int (fun _ => r)
    (fun _ => ⟨hr0, hr1⟩)
  rw [Y.derivationEq]
  exact Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hdp f hf).1

theorem leafModuleMatrix_mul_map_act (D : leibnizDerivativeData Y a H U c Th E) (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1)
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    (hchi : ∀ σ, S.chi σ = inertiaCyclotomicChar p σ)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF)
    {T : Matrix (Fin R) (Fin R) S.PS} (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖)
    (hPin : isSenOperatorAtRadius₃ Y ‖c‖ H (leafModuleMatrix U) T) :
    ∀ τ ∈ H, leafModuleMatrix U τ * T.map (Y.act τ) =
      (leafModuleMatrix U τ).map (fun f => Y.sF * Y.ds f) + T * leafModuleMatrix U τ := by
  intro τ hτ
  have hr0 : 0 < ‖c‖ := D.hc0
  have hr1 : ‖c‖ < 1 := D.hc1
  set r := ‖c‖ with hrdef
  set A := leafModuleMatrix U τ with hA
  set Dd : S.PS → S.PS := fun f => Y.sF * Y.ds f with hDd
  set M : Matrix (Fin R) (Fin R) S.PS := A * T.map (Y.act τ) - (A.map Dd + T * A) with hM
  have hadd : ∀ f g, Y.act τ (f + g) = Y.act τ f + Y.act τ g := fun f g => by
    rw [seriesActionRingHom_apply D.hY, map_add, ← seriesActionRingHom_apply D.hY, ← seriesActionRingHom_apply D.hY]
  have hkey : ∀ v w, hasTwistedActionDerivative Y r H (leafModuleMatrix U) v w → M.mulVec (fun i => Y.act τ (v i)) = 0 := by
    intro v w hd
    have h1 := hPin.1 v w hd
    have h2 := hPin.1 _ _ (differentiableVector_leafModuleAct D ha hcoc hτ hd)
    set x : Fin R → S.PS := fun i => Y.act τ (v i) with hx
    have hrv : cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v = A.mulVec x := rfl
    have hrw : cocycleTwistedAction₂ Y (leafModuleMatrix U) τ w =
        A.mulVec ((fun i => Dd (x i)) + (T.map (Y.act τ)).mulVec x) := by
      show A.mulVec (fun i => Y.act τ (w i)) = _
      congr 1
      rw [h1]
      funext i
      simp only [Pi.add_apply]
      rw [hadd, act_sF_mul_ds D.hY hchi hsF]
      exact congrArg₂ (· + ·) rfl (congrFun (act_mulVec_leafSeries D.hY τ T v) i)
    rw [hrw, hrv] at h2
    have h3 : (fun i => Y.sF * Y.ds (A.mulVec x i)) =
        (A.map Dd).mulVec x + A.mulVec (fun i => Dd (x i)) :=
      sF_mul_ds_mulVec Y A x
    have h4 : A.mulVec ((fun i => Dd (x i)) + (T.map (Y.act τ)).mulVec x) =
        ((A.map Dd).mulVec x + A.mulVec (fun i => Dd (x i))) + T.mulVec (A.mulVec x) := by
      rw [h2]
      funext i
      simp only [Pi.add_apply]
      rw [congrFun h3 i]
      rfl
    rw [Matrix.mulVec_add] at h4
    rw [hM, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h5 : A.mulVec ((T.map (Y.act τ)).mulVec x) =
        (A.map Dd).mulVec x + T.mulVec (A.mulVec x) := by
      have := h4
      rw [add_comm ((A.map Dd).mulVec x), add_assoc] at this
      exact add_left_cancel this
    rw [h5, sub_self]
  have hAm : ∀ i j, A i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i j =>
    map_padicSeries_mem_tateAlgebra hr0 hr1 (U τ i j)
  have hTm : ∀ i j, T.map (Y.act τ) i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i j =>
    (polyradiusGaussNorm_act_le D.hY hr0 hr1 τ _ (hT i j)).1
  have hMm : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
    intro i j
    rw [hM]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    refine Subring.sub_mem _ (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hAm i k) (hTm k j))
      (Subring.add_mem _ (Subring.mul_mem _ (Y.leafCoord_mem r hrad) (ds_mem_tateAlgebra hr0 hr1 Y (hAm i j)))
        (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hT i k) (hAm k j)))
  set B : ℝ := ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin S.g => r) (M i j) with hB
  have hgn : ∀ f : S.PS, 0 ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f := fun f => polyradiusGaussNorm_nonneg _ f
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgn _
  have hBM : ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r) (M i j) ≤ B := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hgn (M i j))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin S.g => r) (M i j))
      (fun j _ => hgn _) (Finset.mem_univ j)
  have hcol : ∀ j, M.mulVec (Pi.single j 1) = 0 := by
    intro j
    set e : Fin R → S.PS := Pi.single j 1 with he
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i => single_one_mem_tateAlgebraEqualRadius (c := c) j i
    set z : Fin R → S.PS := fun i => Y.act τ⁻¹ (e i) with hz
    have hzm : ∀ i, z i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i =>
      (polyradiusGaussNorm_act_le D.hY hr0 hr1 τ⁻¹ _ (hem i)).1
    have hez : ∀ i, Y.act τ (z i) = e i := by
      intro i
      rw [hz]
      simp only
      rw [← act_mul_of_actsBySubstitution D.hY ha, mul_inv_cancel, act_one_of_actsBySubstitution D.hY ha1]
    have hMem : ∀ i, M.mulVec e i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      (mulVec_mem_tateAlgebra_and_vectorGaussNorm_le hr0 M B hB0 hMm hBM e hem).1
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, b, u, hu, hlt⟩ := hPin.2 z hzm ε hε
      choose wl hwl using hu
      set s : Fin R → S.PS := fun i => ∑ l, C (b l) * u l i with hs
      have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun l i => (hwl l).1 i
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i =>
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hum l i)
      set x : Fin R → S.PS := fun i => Y.act τ (s i) with hxd
      have hx : x = ∑ l, (C (τ • b l) : S.PS) • (fun i => Y.act τ (u l i)) := by
        funext i
        rw [hxd, hs]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [seriesActionRingHom_apply D.hY, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ← seriesActionRingHom_apply D.hY, ← seriesActionRingHom_apply D.hY,
          act_C_of_actsBySubstitution D.hY]
      have hMx : M.mulVec x = 0 := by
        rw [hx, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hkey (u l) (wl l) (hwl l), smul_zero]
      have hex : e - x = fun i => Y.act τ (z i - s i) := by
        funext i
        rw [Pi.sub_apply, seriesActionRingHom_apply D.hY, map_sub, ← seriesActionRingHom_apply D.hY,
          ← seriesActionRingHom_apply D.hY, hez]
      have hdm : ∀ i, z i - s i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i =>
        Subring.sub_mem _ (hzm i) (hsm i)
      have hexm : ∀ i, (e - x) i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
        intro i
        rw [hex]
        exact (polyradiusGaussNorm_act_le D.hY hr0 hr1 τ _ (hdm i)).1
      have hvn : vectorGaussNorm r (e - x) ≤ ε := by
        rw [hex]
        refine vectorGaussNorm_le_of_forall_le₂ hε.le fun i => ?_
        refine (polyradiusGaussNorm_act_le D.hY hr0 hr1 τ _ (hdm i)).2.trans ?_
        refine le_trans ?_ hlt.le
        exact polyradiusGaussNorm_le_vectorGaussNorm₂ (fun i => z i - s i) i
      have hMe : M.mulVec e = M.mulVec (e - x) := by
        rw [Matrix.mulVec_sub, hMx, sub_zero]
      rw [hMe]
      have hb := mulVec_mem_tateAlgebra_and_vectorGaussNorm_le hr0 M B hB0 hMm hBM (e - x) hexm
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
    exact eq_zero_of_polyradiusGaussNorm_nonpos₂ hr0 (hMem i) ((polyradiusGaussNorm_le_vectorGaussNorm₂ (M.mulVec e) i).trans hzero)
  have hM0 : M = 0 := by
    ext i j
    have := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at this
    rw [this]
    rfl
  rw [hM] at hM0
  exact sub_eq_zero.mp hM0

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
