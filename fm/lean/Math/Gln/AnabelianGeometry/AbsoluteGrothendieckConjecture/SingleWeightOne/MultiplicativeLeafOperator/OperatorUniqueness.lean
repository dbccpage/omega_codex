import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.OperatorDecomposition

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L)

theorem tateAlgebra_restrict_radius_gaussNorm_le {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r') :
    f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) f ≤ polyradiusGaussNorm (fun _ : Fin S.g => r') f := by
  have h := (tateAlgebraProperties_thm ℂ_[p] S.g).2.2.2.2.2.2.1 (fun _ => r') (fun _ => r) (fun _ => hr0)
    (fun _ => hrr)
  exact ⟨h.1 hf, h.2 f hf⟩

theorem vectorGaussNorm_mono {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') {x : Fin R → S.PS}
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r') : vectorGaussNorm r x ≤ vectorGaussNorm r' x :=
  vectorGaussNorm_le_of_forall_le₂ (vectorGaussNorm_nonneg₂ _) fun i => (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hx i)).2.trans (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i)

theorem leaf_derivative_mono_radius {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') (H : Subgroup (padicInertiaSubgroup p))
    (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS)
    (hactU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r') →
      ∀ i, cocycleTwistedAction₂ Y U' σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r')
    {v w : Fin R → S.PS} (hd : hasTwistedActionDerivative Y r' H U' v w) : hasTwistedActionDerivative Y r H U' v w := by
  obtain ⟨hv, hw, Hv, hHo, hHle, hfx, ht⟩ := hd
  refine ⟨fun i => (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hv i)).1, fun i => (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hw i)).1,
    Hv, hHo, hHle, hfx, ?_⟩
  refine squeeze_zero (fun σ => vectorGaussNorm_nonneg₂ _) (fun σ => ?_) ht
  have hm : ∀ i, C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U' σ v i - v i) - w i ∈
      tateAlgebraEqualRadius ℂ_[p] S.g r' := fun i =>
    Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _)
      (Subring.sub_mem _ (hactU σ v hv i) (hv i))) (hw i)
  exact vectorGaussNorm_mono (x := fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U' σ v i - v i) - w i)
    hr0 hrr hm

theorem vectorGaussNorm_mulVec_le₃ {r : ℝ} (hr0 : 0 < r) (M : Matrix (Fin R) (Fin R) S.PS)
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r) (M i j) ≤ B) (x : Fin R → S.PS)
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) :
    (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧ vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have hmem : ∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
    intro i
    show (∑ j, M i j * x j) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  refine ⟨hmem, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun i => ?_⟩
  show polyradiusGaussNorm (fun _ : Fin S.g => r) (∑ j, M i j * x j) ≤ _
  refine AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.der_gauss_sum hr0 _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
    (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun j _ => ?_
  rw [gaussNorm_equalRadius_mul hr0 (hM i j) (hx j)]
  exact mul_le_mul (hB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ j) (polyradiusGaussNorm_nonneg _ _) hB0

theorem pinned_operator_unique {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') (H : Subgroup (padicInertiaSubgroup p))
    (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS)
    (hactU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r') →
      ∀ i, cocycleTwistedAction₂ Y U' σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r')
    {T T' : Matrix (Fin R) (Fin R) S.PS} (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hT' : ∀ i j, T' i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r')
    (hP : isSenOperatorAtRadius₃ Y r H U' T) (hP' : isSenOperatorAtRadius₃ Y r' H U' T') : T = T' := by
  have hr'0 : 0 < r' := lt_of_lt_of_le hr0 hrr
  set M : Matrix (Fin R) (Fin R) S.PS := T - T' with hMdef
  have hMm : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i j =>
    Subring.sub_mem _ (hT i j) (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hT' i j)).1
  have hkey : ∀ u w, hasTwistedActionDerivative Y r' H U' u w → M.mulVec u = 0 := by
    intro u w hd
    have h1 := hP.1 u w (leaf_derivative_mono_radius Y hr0 hrr H U' hactU hd)
    have h2 := hP'.1 u w hd
    rw [h1] at h2
    have h3 : T.mulVec u = T'.mulVec u := by
      funext i
      have := congrFun h2 i
      exact add_left_cancel this
    rw [hMdef, Matrix.sub_mulVec, h3, sub_self]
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
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r' := by
      intro i
      rw [he]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    have hemr : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i => (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hem i)).1
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, b, u, hu, hlt⟩ := hP'.2 e hem ε hε
      choose wl hwl using hu
      have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r' := fun l i => (hwl l).1 i
      set s : Fin R → S.PS := fun i => ∑ l, C (b l) * u l i with hs
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r' := fun i =>
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hum l i)
      have hMs : M.mulVec s = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, hs, Finset.mul_sum, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have := congrFun (hkey (u l) (wl l) (hwl l)) i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [show (∑ x, M i x * (C (b l) * u l x)) = C (b l) * ∑ x, M i x * u l x by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, this, mul_zero]
      have hexm : ∀ i, (e - s) i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r' := fun i => by
        rw [Pi.sub_apply]; exact Subring.sub_mem _ (hem i) (hsm i)
      have hMe : M.mulVec e = M.mulVec (e - s) := by
        rw [Matrix.mulVec_sub, hMs, sub_zero]
      rw [hMe]
      have hb := vectorGaussNorm_mulVec_le₃ hr0 M hMm B hB0 hBM (e - s) fun i => (tateAlgebra_restrict_radius_gaussNorm_le hr0 hrr (hexm i)).1
      refine hb.2.trans (mul_le_mul_of_nonneg_left ((vectorGaussNorm_mono hr0 hrr hexm).trans hlt.le) hB0)
    have hzero : vectorGaussNorm r (M.mulVec e) ≤ 0 := by
      by_contra hc
      push Not at hc
      set x := vectorGaussNorm r (M.mulVec e)
      have h := hsmall (x / (2 * (B + 1))) (div_pos hc (by linarith))
      have : B * (x / (2 * (B + 1))) < x := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hMem := (vectorGaussNorm_mulVec_le₃ hr0 M hMm B hB0 hBM e hemr).1
    funext i
    have hi : polyradiusGaussNorm (fun _ : Fin S.g => r) (M.mulVec e i) = 0 :=
      le_antisymm ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans hzero) (hgn _)
    exact (polyradiusGaussNorm_eq_zero_iff (fun _ => hr0) (hMem i)).1 hi
  have hM0 : M = 0 := by
    ext i j
    have := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at this
    rw [this]
    rfl
  rw [hMdef] at hM0
  exact sub_eq_zero.mp hM0

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
