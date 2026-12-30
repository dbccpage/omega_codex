import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.PowerBounded

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
  {g : ℕ} (r : ℝ) [hr : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
  (a : C') (ha : ‖a‖ = r) [Fact ((ε : ℝ) < 1)] (hε : 0 < ε)
include ha

theorem tatePowerBounded_reduction_content (v : tatePowerBounded (C' := C') (g := g) r)
    (hv : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1) :
    tateReductionHom ε r a ha hε v ∈ contentOneSubmonoid (unitBallModSmall C' ε) g := by
  rw [norm_algebraMap_tateGaussField_eq_gaussNorm] at hv
  have hv0 : (v.1 : MvPowerSeries (Fin g) C') ≠ 0 := by
    intro h0
    rw [h0] at hv
    have : polyradiusGaussNorm (fun _ : Fin g => r) (0 : MvPowerSeries (Fin g) C') = 0 :=
      MvPowerSeries.gaussNorm_zero _ _ norm_zero
    rw [this] at hv; exact zero_ne_one hv
  obtain ⟨J0, hJ0⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hr.out v.1.2 hv0
  rw [hv] at hJ0
  show MvPolynomial.map (IsLocalRing.residue (unitBallModSmall C' ε)) (tateReductionHom ε r a ha hε v) ≠ 0
  intro h0
  have hc := congrArg (fun P => MvPolynomial.coeff J0 P) h0
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, tateReductionHom_coeff, rescaledCoeffClass_eq] at hc
  have hn1 : ‖coeff J0 (v.1 : MvPowerSeries (Fin g) C') * a ^ (J0.sum fun _ k => k)‖ = 1 := by
    rw [norm_coeff_mul_pow_sum r a ha]; exact hJ0
  have h1 := hn1.le
  unfold residueClassModSmall at hc
  rw [dif_pos h1] at hc
  have hne : coeff J0 (v.1 : MvPowerSeries (Fin g) C') * a ^ (J0.sum fun _ k => k) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  have hinv : (coeff J0 (v.1 : MvPowerSeries (Fin g) C') * a ^ (J0.sum fun _ k => k))⁻¹ ∈ unitBallValuationSubring C' := by
    show ‖(coeff J0 (v.1 : MvPowerSeries (Fin g) C') * a ^ (J0.sum fun _ k => k))⁻¹‖ ≤ 1
    rw [norm_inv, hn1, inv_one]
  have hu : IsUnit (⟨_, h1⟩ : unitBallValuationSubring C') := by
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : unitBallValuationSubring C')) ?_
    ext1
    exact mul_inv_cancel₀ hne
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (hu.map _) hc

omit hε in
theorem exists_tatePowerBounded_rep_of_norm_le_one (x : tateGaussField C' g (fun _ : Fin g => r)) (hx : ‖x‖ ≤ 1) :
    ∃ u v : tatePowerBounded (C' := C') (g := g) r,
      ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1 ∧
      algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) =
        x * algebraMap _ _ (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) := by
  obtain ⟨u', v', hv', rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (fun _ : Fin g => r)) x
  have hv0 : v' ≠ 0 := nonZeroDivisors.ne_zero hv'
  have hv0' : (v' : MvPowerSeries (Fin g) C') ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hva : algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) v' ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv'
  obtain ⟨J, hJ⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hr.out v'.2 hv0'
  set b := coeff J (v' : MvPowerSeries (Fin g) C') * a ^ (J.sum fun _ k => k) with hbdef
  have hb : ‖b‖ = polyradiusGaussNorm (fun _ : Fin g => r) (v' : MvPowerSeries (Fin g) C') := by
    rw [hbdef, norm_coeff_mul_pow_sum r a ha, hJ]
  have hbpos : 0 < ‖b‖ := by rw [hb]; exact polyradiusGaussNorm_pos hr.out v'.2 hv0'
  have hb0 : b ≠ 0 := norm_pos_iff.1 hbpos
  set c := tateConst (fun _ : Fin g => r) b⁻¹
  have hcn : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) c‖ = ‖b‖⁻¹ := by
    rw [norm_algebraMap_tateConst, norm_inv]
  have hvn : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v' * c)‖ = 1 := by
    rw [map_mul, norm_mul, hcn, norm_algebraMap_tateGaussField_eq_gaussNorm, ← hb, mul_inv_cancel₀ hbpos.ne']
  have hun : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u' * c)‖ ≤ 1 := by
    have : algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u' * c) =
        (algebraMap _ _ u' / algebraMap _ _ v') * algebraMap _ _ (v' * c) := by
      rw [map_mul, map_mul]; field_simp
    rw [this, norm_mul, hvn, mul_one]; exact hx
  refine ⟨⟨u' * c, hun⟩, ⟨v' * c, hvn.le⟩, hvn, ?_⟩
  show algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u' * c) =
    (algebraMap _ _ u' / algebraMap _ _ v') * algebraMap _ _ (v' * c)
  rw [map_mul, map_mul]; field_simp

theorem tatePowerBounded_reduction_aux (u v u' v' : tatePowerBounded (C' := C') (g := g) r)
    (hv : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1)
    (hv' : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v' : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1)
    (h : algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) *
        algebraMap _ _ (v' : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) =
      algebraMap _ _ (u' : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) *
        algebraMap _ _ (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))) :
    IsLocalization.mk' (contentOneLocalization (unitBallModSmall C' ε) g) (tateReductionHom ε r a ha hε u)
        (⟨_, tatePowerBounded_reduction_content ε r a ha hε v hv⟩ : contentOneSubmonoid (unitBallModSmall C' ε) g) =
      IsLocalization.mk' (contentOneLocalization (unitBallModSmall C' ε) g) (tateReductionHom ε r a ha hε u')
        (⟨_, tatePowerBounded_reduction_content ε r a ha hε v' hv'⟩ : contentOneSubmonoid (unitBallModSmall C' ε) g) := by
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  have h1 : u * v' = u' * v := by
    apply Subtype.ext
    apply IsFractionRing.injective (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
    simp only [Subring.coe_mul, map_mul]
    exact h
  show tateReductionHom ε r a ha hε v' * tateReductionHom ε r a ha hε u =
    tateReductionHom ε r a ha hε v * tateReductionHom ε r a ha hε u'
  rw [← map_mul, ← map_mul, mul_comm v' u, h1, mul_comm]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
