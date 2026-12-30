import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.SubstitutionDerivatives

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section PU

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
  {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

theorem mem_tateAlgebraEqualRadius_padicComplex_of_radius_le {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') {f : (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r') :
    f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) f ≤ polyradiusGaussNorm (fun _ : Fin g => r') f := by
  have h := (tateAlgebraProperties_thm ℂ_[p] g).2.2.2.2.2.2.1 (fun _ => r') (fun _ => r) (fun _ => hr0)
    (fun _ => hrr)
  exact ⟨h.1 hf, h.2 f hf⟩

theorem vectorGaussNorm_mono_radius {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') {x : Fin R → (MvPowerSeries (Fin g) ℂ_[p])}
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r') : vectorGaussNorm r x ≤ vectorGaussNorm r' x :=
  vectorGaussNorm_le_of_forall_le₂ (vectorGaussNorm_nonneg₂ _) fun i => (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hx i)).2.trans (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i)

theorem hasSenDerivative_mono_radius {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') (H : Subgroup (padicInertiaSubgroup p))
    (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hactU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r') →
      ∀ i, cocycleTwistedAction Y U' σ v i ∈ tateAlgebraEqualRadius ℂ_[p] g r')
    {v w : Fin R → (MvPowerSeries (Fin g) ℂ_[p])} (hd : hasSenDerivative Y r' H U' v w) : hasSenDerivative Y r H U' v w := by
  obtain ⟨hv, hw, Hv, hHo, hHle, hfx, ht⟩ := hd
  refine ⟨fun i => (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hv i)).1, fun i => (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hw i)).1,
    Hv, hHo, hHle, hfx, ?_⟩
  refine squeeze_zero (fun σ => vectorGaussNorm_nonneg₂ _) (fun σ => ?_) ht
  have hm : ∀ i, C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction Y U' σ v i - v i) - w i ∈
      tateAlgebraEqualRadius ℂ_[p] g r' := fun i =>
    Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _)
      (Subring.sub_mem _ (hactU σ v hv i) (hv i))) (hw i)
  exact vectorGaussNorm_mono_radius (x := fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction Y U' σ v i - v i) - w i)
    hr0 hrr hm

theorem mulVec_mem_tateAlgebra_and_vectorGaussNorm_le₂ {r : ℝ} (hr0 : 0 < r) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ B) (x : Fin R → (MvPowerSeries (Fin g) ℂ_[p]))
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have hmem : ∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
    intro i
    show (∑ j, M i j * x j) ∈ tateAlgebraEqualRadius ℂ_[p] g r
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  refine ⟨hmem, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun i => ?_⟩
  show polyradiusGaussNorm (fun _ : Fin g => r) (∑ j, M i j * x j) ≤ _
  refine AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.der_gauss_sum hr0 _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
    (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun j _ => ?_
  rw [gaussNorm_equalRadius_mul hr0 (hM i j) (hx j)]
  exact mul_le_mul (hB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ j) (polyradiusGaussNorm_nonneg _ _) hB0

theorem isSenOperatorAtRadius_unique {r r' : ℝ} (hr0 : 0 < r) (hrr : r ≤ r') (H : Subgroup (padicInertiaSubgroup p))
    (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hactU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r') →
      ∀ i, cocycleTwistedAction Y U' σ v i ∈ tateAlgebraEqualRadius ℂ_[p] g r')
    {T T' : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])} (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hT' : ∀ i j, T' i j ∈ tateAlgebraEqualRadius ℂ_[p] g r')
    (hP : isSenOperatorAtRadius Y Ed r H U' T) (hP' : isSenOperatorAtRadius Y Ed r' H U' T') : T = T' := by
  have hr'0 : 0 < r' := lt_of_lt_of_le hr0 hrr
  set M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]) := T - T' with hMdef
  have hMm : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i j =>
    Subring.sub_mem _ (hT i j) (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hT' i j)).1
  have hkey : ∀ u w, hasSenDerivative Y r' H U' u w → M.mulVec u = 0 := by
    intro u w hd
    have h1 := hP.1 u w (hasSenDerivative_mono_radius Y hr0 hrr H U' hactU hd)
    have h2 := hP'.1 u w hd
    rw [h1] at h2
    have h3 : T.mulVec u = T'.mulVec u := by
      funext i
      have := congrFun h2 i
      exact add_left_cancel this
    rw [hMdef, Matrix.sub_mulVec, h3, sub_self]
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
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] g r' := by
      intro i
      rw [he]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    have hemr : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hem i)).1
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, b, u, hu, hlt⟩ := hP'.2 e hem ε hε
      choose wl hwl using hu
      have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g r' := fun l i => (hwl l).1 i
      set s : Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun i => ∑ l, C (b l) * u l i with hs
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] g r' := fun i =>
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
      have hexm : ∀ i, (e - s) i ∈ tateAlgebraEqualRadius ℂ_[p] g r' := fun i => by
        rw [Pi.sub_apply]; exact Subring.sub_mem _ (hem i) (hsm i)
      have hMe : M.mulVec e = M.mulVec (e - s) := by
        rw [Matrix.mulVec_sub, hMs, sub_zero]
      rw [hMe]
      have hb := mulVec_mem_tateAlgebra_and_vectorGaussNorm_le₂ hr0 M hMm B hB0 hBM (e - s) fun i => (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le hr0 hrr (hexm i)).1
      refine hb.2.trans (mul_le_mul_of_nonneg_left ((vectorGaussNorm_mono_radius hr0 hrr hexm).trans hlt.le) hB0)
    have hzero : vectorGaussNorm r (M.mulVec e) ≤ 0 := by
      by_contra hc
      push Not at hc
      set x := vectorGaussNorm r (M.mulVec e)
      have h := hsmall (x / (2 * (B + 1))) (div_pos hc (by linarith))
      have : B * (x / (2 * (B + 1))) < x := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hMem := (mulVec_mem_tateAlgebra_and_vectorGaussNorm_le₂ hr0 M hMm B hB0 hBM e hemr).1
    funext i
    have hi : polyradiusGaussNorm (fun _ : Fin g => r) (M.mulVec e i) = 0 :=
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


end PU

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
