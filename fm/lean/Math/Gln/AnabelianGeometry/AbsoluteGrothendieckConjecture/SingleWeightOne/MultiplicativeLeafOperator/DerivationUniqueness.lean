import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundedDerivations

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem bounded_derivation_eq_zero_of_coordinates {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1)
    (D : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (f + f') = D f + D f')
    (hsmul : ∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (C a * f) = C a * D f)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (D f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => r) f)
    (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D (f * f') = D f * f' + f * D f')
    (s : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hs : ∀ k, s k ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hJ : IsUnit (Matrix.det (Matrix.of fun k j : Fin g => coeff (Finsupp.single j 1) (s k))))
    (hDs : ∀ k, D (s k) = 0) : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f = 0 := by
  have hch := der_chain D hadd hsmul hleib hr0 hmem hbd
  set J : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) ℂ_[p]) :=
    Matrix.of fun k i => pderiv (R := ℂ_[p]) i (s k) with hJdef
  set w : Fin g → MvPowerSeries (Fin g) ℂ_[p] := fun i => D (X i) with hw
  have hJw : J.mulVec w = 0 := by
    funext k
    rw [Pi.zero_apply, ← hDs k, hch (s k) (hs k)]
    simp [Matrix.mulVec, dotProduct, hJdef, hw]
  have hdet : IsUnit J.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    convert hJ using 2
    ext k j
    simp [hJdef, RingHom.mapMatrix_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  have hw0 : w = 0 := by
    have := congrArg (J⁻¹.mulVec) hJw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  intro f hf
  rw [hch f hf]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : D (X i) = 0 := congrFun hw0 i
  rw [this, mul_zero]

theorem bounded_derivation_eq_mul_ds_of_coordinates {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (D : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (f + f') = D f + D f')
    (hsmul : ∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (C a * f) = C a * D f)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (D f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => r) f)
    (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D (f * f') = D f * f' + f * D f')
    (Q : MvPowerSeries (Fin g) ℂ_[p]) (hQ : Q ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (ds : Derivation ℂ_[p] (MvPowerSeries (Fin g) ℂ_[p]) (MvPowerSeries (Fin g) ℂ_[p]))
    (cs : ℂ_[p]) (gc : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hgc : ∀ i I, ‖coeff I (gc i)‖ ≤ 1)
    (hds : ∀ f, ds f = C cs * vectorFieldDerivation gc f)
    (s : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hs : ∀ k, s k ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hJ : IsUnit (Matrix.det (Matrix.of fun k j : Fin g => coeff (Finsupp.single j 1) (s k))))
    (hDs : ∀ k, D (s k) = Q * ds (s k)) : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f = Q * ds f := by
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] g
  have hnorm := hI0.1 (fun _ => r) (fun _ => hr0)
  have hmul := hI0.2.1 (fun _ => r) (fun _ => hr0)
  have hdp := hI0.2.2.2.2.2.1 gc hgc (fun _ => r) (fun _ => ⟨hr0, hr1⟩)
  have hdsm : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ds f ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun f hf => by
    rw [hds]; exact mul_mem (der_C_mem r cs) (hdp f hf).1
  have hdsb : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (ds f) ≤ (‖cs‖ * (1 / r)) * polyradiusGaussNorm (fun _ : Fin g => r) f := by
    intro f hf
    rw [hds, hmul _ (der_C_mem r cs) _ (hdp f hf).1, hnorm.2.2.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hdp f hf).2 (1 / r) (by positivity) (fun _ => le_rfl))
      (norm_nonneg _)
  set D' : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p] := fun f => D f - Q * ds f
    with hD'
  have hmem' : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D' f ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun f hf =>
    sub_mem (hmem f hf) (mul_mem hQ (hdsm f hf))
  have hadd' : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D' (f + f') = D' f + D' f' := by
    intro f hf f' hf'
    simp only [hD']
    rw [hadd f hf f' hf', map_add]
    ring
  have hsmul' : ∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D' (C a * f) = C a * D' f := by
    intro a f hf
    simp only [hD']
    have hds_smul : ds (C a * f) = C a * ds f := by
      rw [← MvPowerSeries.smul_eq_C_mul, ds.map_smul, MvPowerSeries.smul_eq_C_mul]
    rw [hsmul a f hf, hds_smul]
    ring
  have hbd' : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (D' f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => r) f := by
    obtain ⟨Cd, hCd⟩ := hbd
    refine ⟨max (max Cd 0) (polyradiusGaussNorm (fun _ : Fin g => r) Q * (‖cs‖ * (1 / r))), fun f hf => ?_⟩
    have hf0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) f := (hnorm.1 f hf).1
    refine (der_gauss_sub hr0 (hmem f hf) (mul_mem hQ (hdsm f hf))).trans (max_le ?_ ?_)
    · exact (hCd f hf).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hf0)
    · rw [hmul _ hQ _ (hdsm f hf)]
      refine (mul_le_mul_of_nonneg_left (hdsb f hf) (hnorm.1 Q hQ).1).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hf0
  have hleib' : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D' (f * f') = D' f * f' + f * D' f' := by
    intro f hf f' hf'
    simp only [hD']
    rw [hleib f hf f' hf', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  intro f hf
  have := bounded_derivation_eq_zero_of_coordinates hr0 hr1 D' hmem' hadd' hsmul' hbd' hleib' s hs hJ
    (fun k => by simp only [hD']; rw [hDs k, sub_self]) f hf
  simp only [hD'] at this
  exact sub_eq_zero.1 this

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
