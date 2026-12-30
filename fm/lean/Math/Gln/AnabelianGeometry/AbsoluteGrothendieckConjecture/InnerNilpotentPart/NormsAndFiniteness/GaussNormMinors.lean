import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra

namespace AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

theorem gaussNormBound_mono {f : MvPowerSeries (Fin h) ℂ_[p]} {B B' : ℝ} (H : HasTateGaussNormLe p k f B) (hB : B ≤ B') : HasTateGaussNormLe p k f B' :=
  ⟨H.1, H.2.trans hB⟩

theorem nonneg_of_gaussNormBound {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (H : HasTateGaussNormLe p k f B) : 0 ≤ B :=
  (polyradiusGaussNorm_nonneg _ f).trans H.2

theorem nm_neg {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (H : HasTateGaussNormLe p k f B) : HasTateGaussNormLe p k (-f) B :=
  ⟨(tateAlgebraEqualRadius ℂ_[p] h _).neg_mem H.1, by rw [secondMoment_gauss_neg p]; exact H.2⟩

theorem nm_add {f g : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (H : HasTateGaussNormLe p k f B) (H' : HasTateGaussNormLe p k g B) : HasTateGaussNormLe p k (f + g) B :=
  ⟨add_mem H.1 H'.1, (gaussNorm_equalRadius_add_le_max (torsionRadius_pos (p := p) k) H.1 H'.1).trans (max_le H.2 H'.2)⟩

theorem gaussNormBound_mul₂ {f g : MvPowerSeries (Fin h) ℂ_[p]} {B B' : ℝ} (H : HasTateGaussNormLe p k f B) (H' : HasTateGaussNormLe p k g B') :
    HasTateGaussNormLe p k (f * g) (B * B') :=
  ⟨mul_mem H.1 H'.1, by
    rw [gaussNorm_equalRadius_mul (torsionRadius_pos (p := p) k) H.1 H'.1]
    exact mul_le_mul H.2 H'.2 (polyradiusGaussNorm_nonneg _ g) (nonneg_of_gaussNormBound H)⟩

theorem gaussNormBound_C (a : ℂ_[p]) : HasTateGaussNormLe p k (MvPowerSeries.C a : MvPowerSeries (Fin h) ℂ_[p]) ‖a‖ :=
  ⟨MvPowerSeries.isRestricted_C _ _, (polyradiusGaussNorm_C _ a).le⟩

theorem gaussNormBound_one : HasTateGaussNormLe p k (1 : MvPowerSeries (Fin h) ℂ_[p]) 1 := by
  have H := gaussNormBound_C (p := p) (h := h) (k := k) 1
  rwa [map_one, norm_one] at H

theorem nm_zero : HasTateGaussNormLe p k (0 : MvPowerSeries (Fin h) ℂ_[p]) 0 := by
  have H := gaussNormBound_C (p := p) (h := h) (k := k) 0
  rwa [map_zero, norm_zero] at H

theorem gaussNormBound_prod {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries (Fin h) ℂ_[p]) (B : ι → ℝ)
    (H : ∀ i ∈ s, HasTateGaussNormLe p k (f i) (B i)) : HasTateGaussNormLe p k (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussNormBound_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact gaussNormBound_mul₂ (H a (Finset.mem_insert_self a s)) (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

theorem gaussNormBound_sum {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries (Fin h) ℂ_[p]) {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ i ∈ s, HasTateGaussNormLe p k (f i) B) : HasTateGaussNormLe p k (∑ i ∈ s, f i) B :=
  sum_mem_and_polyradiusGaussNorm_sum_le p (torsionRadius_pos (p := p) k) s f hB H

theorem gaussNormBound_det {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι (MvPowerSeries (Fin h) ℂ_[p]))
    (w : ι → ι → ℝ) {D : ℝ} (hD : 0 ≤ D) (H : ∀ i j, HasTateGaussNormLe p k (N i j) (w i j))
    (hw : ∀ σ : Equiv.Perm ι, ∏ i, w (σ i) i ≤ D) : HasTateGaussNormLe p k N.det D := by
  rw [Matrix.det_apply]
  refine gaussNormBound_sum _ _ hD fun σ _ => ?_
  have hP := gaussNormBound_mono (gaussNormBound_prod Finset.univ (fun i => N (σ i) i) _ fun i _ => H (σ i) i) (hw σ)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul]
    exact nm_neg hP

def borderedMatrixWeight (n : ℕ) (a b c : ℝ) : Fin n ⊕ Unit → Fin n ⊕ Unit → ℝ
  | Sum.inl _, Sum.inl _ => a
  | Sum.inl _, Sum.inr _ => b
  | Sum.inr _, Sum.inl _ => c
  | Sum.inr _, Sum.inr _ => 1

theorem prod_borderedMatrixWeight_le (m : ℕ) (a b c : ℝ) (σ : Equiv.Perm (Fin (m + 1) ⊕ Unit)) :
    ∏ i, borderedMatrixWeight (m + 1) a b c (σ i) i ≤ max (a ^ (m + 1)) (a ^ m * (b * c)) := by
  have key : ∀ j : Fin (m + 1), σ (Sum.inl j) ≠ Sum.inr () → borderedMatrixWeight (m + 1) a b c (σ (Sum.inl j)) (Sum.inl j) = a := by
    intro j hj
    rcases hx : σ (Sum.inl j) with i | u
    · rfl
    · exact absurd hx hj
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
  rcases hx : σ.symm (Sum.inr ()) with j0 | u
  · have h0 : σ (Sum.inl j0) = Sum.inr () := by rw [← hx, Equiv.apply_symm_apply]
    have h1 : borderedMatrixWeight (m + 1) a b c (σ (Sum.inr default)) (Sum.inr default) = b := by
      rcases hy : σ (Sum.inr default) with i | u
      · rfl
      · exact absurd (σ.injective (hy.trans h0.symm)) (by simp)
    rw [h1, Fin.prod_univ_succAbove _ j0, h0, Finset.prod_congr rfl fun j _ => key _ fun hj =>
      Fin.succAbove_ne j0 j (Sum.inl_injective (σ.injective (hj.trans h0.symm)))]
    refine le_max_of_le_right (le_of_eq ?_)
    simp only [borderedMatrixWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have h0 : σ (Sum.inr ()) = Sum.inr () := by
      conv_rhs => rw [← σ.apply_symm_apply (Sum.inr ()), hx]
    rw [show σ (Sum.inr default) = Sum.inr () from h0, Finset.prod_congr rfl fun j _ => key j fun hj =>
      absurd (σ.injective (hj.trans h0.symm)) (by simp)]
    refine le_max_of_le_left (le_of_eq ?_)
    simp [borderedMatrixWeight]

theorem gaussNormAlgebraBounds_holds₂ (p : ℕ) [Fact p.Prime] : GaussNormAlgebraBounds p := by
  intro h k
  refine ⟨fun f g B H H' => ⟨nm_add H H', by rw [sub_eq_add_neg]; exact nm_add H (nm_neg H')⟩,
    fun f g B B' H H' => gaussNormBound_mul₂ H H', gaussNormBound_C, ?_⟩
  intro R m M u v a b c hM hu hv ha hb hc I J
  have hD : 0 ≤ max (a ^ (m + 1)) (a ^ m * (b * c)) := le_max_of_le_left (pow_nonneg ha _)
  unfold sortedMinor
  split_ifs with hIJ
  · have e := Matrix.det_fromBlocks_one₂₂
      (Matrix.of fun i j : Fin (m + 1) => M (I.orderEmbOfFin hIJ.1 i) (J.orderEmbOfFin hIJ.2 j))
      (Matrix.of fun (i : Fin (m + 1)) (_ : Unit) => u (I.orderEmbOfFin hIJ.1 i))
      (Matrix.of fun (_ : Unit) (j : Fin (m + 1)) => -v (J.orderEmbOfFin hIJ.2 j))
    have H := gaussNormBound_det (p := p) (h := h) (k := k) (fromBlocks
      (Matrix.of fun i j : Fin (m + 1) => M (I.orderEmbOfFin hIJ.1 i) (J.orderEmbOfFin hIJ.2 j))
      (Matrix.of fun (i : Fin (m + 1)) (_ : Unit) => u (I.orderEmbOfFin hIJ.1 i))
      (Matrix.of fun (_ : Unit) (j : Fin (m + 1)) => -v (J.orderEmbOfFin hIJ.2 j)) 1) (borderedMatrixWeight (m + 1) a b c) hD (fun i j => ?_) (prod_borderedMatrixWeight_le m a b c)
    · rw [e] at H
      convert H using 2
      ext1 i j
      simp [Matrix.mul_apply, vecMulVec_apply]
    · rcases i with i | i <;> rcases j with j | j
      · exact hM _ _
      · exact hu _
      · exact nm_neg (hv _)
      · simpa [borderedMatrixWeight] using gaussNormBound_one
  · exact gaussNormBound_mono nm_zero hD
end
end AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
