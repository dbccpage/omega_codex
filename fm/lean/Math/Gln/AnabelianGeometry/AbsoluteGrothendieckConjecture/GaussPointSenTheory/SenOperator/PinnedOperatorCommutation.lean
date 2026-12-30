import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Com

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem derivation_mulVec₂ {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} (hEdadd : ∀ f f', Ed (f + f') = Ed f + Ed f')
    (hEdmul : ∀ f f', Ed (f * f') = Ed f * f' + f * Ed f') (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    (fun i => Ed (A.mulVec x i)) = (A.map Ed).mulVec x + A.mulVec (fun i => Ed (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply]
  rw [show Ed (∑ k, A i k * x k) = (AddMonoidHom.mk' Ed hEdadd) (∑ k, A i k * x k) from rfl, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show Ed (A i k * x k) = _
  rw [hEdmul]

theorem vectorGaussNorm_mulVec_le {r : ℝ} (hr : 0 < r) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (B : ℝ)
    (hB : 0 ≤ B) (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hMB : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ B) (x : Fin R → (MvPowerSeries (Fin g) ℂ_[p]))
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧
      vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have happ : ∀ i, M.mulVec x i = ∑ j, M i j * x j := fun i => rfl
  have hm : ∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => by
    rw [happ]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  refine ⟨hm, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun i => ?_⟩
  rw [happ]
  refine der_gauss_sum hr _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
    (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun j _ => ?_
  rw [gaussNorm_equalRadius_mul hr (hM i j) (hx j)]
  exact mul_le_mul (hMB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ x j) (polyradiusGaussNorm_nonneg _ _) hB

theorem eq_zero_of_polyradiusGaussNorm_nonpos₃ {r : ℝ} (hr0 : 0 < r) {f : (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (h : polyradiusGaussNorm (fun _ : Fin g => r) f ≤ 0) : f = 0 :=
  (polyradiusGaussNorm_eq_zero_iff (fun _ => hr0) hf).1 (le_antisymm h (polyradiusGaussNorm_nonneg _ _))

theorem map_padicInt_mem_tateAlgebra {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : padicIntMvPowerSeries p g) :
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨hr0, hr1⟩) (fun t => by
    rw [coeff_map]; exact AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one _)).1

theorem cocycle_mul_map_senOperator_eq (D : radiusDerivativeData Y a H U c Th E) (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1)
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
    have h2 := hPin.1 _ _ (derivative_cocycleTwistedAction_conj D ha hcoc hτ hd)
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
      rw [← substAction_mul D.hY ha, mul_inv_cancel, substAction_one D.hY ha1]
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


end Com

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
