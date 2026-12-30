import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.MatrixEntries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.BoundedDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Gen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def cocycleActionMatrix [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v : K) (σ : baseGaloisGroup p) :
    Fin R × ℕ → Fin R × ℕ → K :=
  substitutionMatrix₂ v (σ • v) ((U σ).map (MvPowerSeries.map ι)) (padicBinomialSeries₂ ι (cyclotomicCharValue p σ) - 1)

theorem cocycleActionMatrix_apply [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v : K) (σ : baseGaloisGroup p)
    (a b : Fin R × ℕ) :
    cocycleActionMatrix ι U v σ a b = v ^ a.2 * ((σ • v) ^ b.2)⁻¹ * ι (cocycleMatrixPadicCoeff U σ a.1 b.1 a.2 b.2) :=
  cocycleMatrix_entry_eq ι U σ v (σ • v) a b

theorem cocycleActionMatrix_le [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (hι : ∀ x, ‖ι x‖ ≤ 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v : K)
    (σ : baseGaloisGroup p) (hsv : ‖σ • v‖ = ‖v‖) (hv : v ≠ 0) (a b : Fin R × ℕ) :
    ‖cocycleActionMatrix ι U v σ a b‖ ≤ ‖v‖ ^ (a.2 - b.2) := by
  rw [cocycleActionMatrix_apply]
  rcases lt_or_ge a.2 b.2 with h | h
  · rw [cocycleMatrixPadicCoeff_lt U σ a.1 b.1 h, map_zero, mul_zero, norm_zero]
    positivity
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsv]
    have e : ‖v‖ ^ a.2 = ‖v‖ ^ (a.2 - b.2) * ‖v‖ ^ b.2 := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, mul_inv_cancel_right₀ (pow_pos hv0 _).ne']
    exact mul_le_of_le_one_right (by positivity) (hι _)

theorem tendsto_snd_cofinite_fin_prod :
    Tendsto (fun a : Fin R × ℕ => a.2) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun b => ?_
  refine Set.Finite.to_subtype ((Set.finite_range fun i : Fin R => (i, b)).subset ?_)
  intro a ha
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha
  exact ⟨a.1, by rw [← ha]⟩

theorem tendsto_pow_snd_sub_cofinite {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    Tendsto (fun a : Fin R × ℕ => x ^ (a.2 - k)) cofinite (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => x ^ (n - k)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_sub_atTop_nat k)
  exact h2.comp tendsto_snd_cofinite_fin_prod

theorem cocycleActionMatrix_isNullColMatrix [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (hι : ∀ x, ‖ι x‖ ≤ 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v : K)
    (σ : baseGaloisGroup p) (hsv : ‖σ • v‖ = ‖v‖) (hv : v ≠ 0) (hv1 : ‖v‖ < 1) :
    isNullColMatrix (cocycleActionMatrix ι U v σ) ∧ ∀ a b, ‖cocycleActionMatrix ι U v σ a b‖ ≤ 1 := by
  have hle : ∀ a b, ‖cocycleActionMatrix ι U v σ a b‖ ≤ 1 := fun a b =>
    (cocycleActionMatrix_le ι hι U v σ hsv hv a b).trans (pow_le_one₀ (norm_nonneg _) hv1.le)
  refine ⟨⟨⟨1, hle⟩, fun b => ?_⟩, hle⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun a => cocycleActionMatrix_le ι hι U v σ hsv hv a b)
    (tendsto_pow_snd_sub_cofinite (norm_nonneg _) hv1 b.2)

end Gen

theorem norm_padicIntReduction_le_one (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CharP Cb p] (x : ℤ_[p]) : ‖padicIntReduction p Cb x‖ ≤ 1 := by
  unfold padicIntReduction
  rw [RingHom.comp_apply]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (PadicInt.toZMod x : ZMod p) = (n : ZMod p) :=
    ⟨(PadicInt.toZMod x).val, (ZMod.natCast_zmod_val _).symm⟩
  rw [hn, map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one Cb n

theorem tiltCocycle_eq_cocycleActionMatrix {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb) :
    tiltCocycle p U vb = cocycleActionMatrix (padicIntReduction p Cb) U vb := rfl

theorem untiltCocycle_eq_cocycleActionMatrix {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb)
    (n : ℕ) : untiltCocycle p TD U vb n = cocycleActionMatrix (rankOneBaseCp p).ι U (sharpRadiusElement p TD vb n) := rfl

theorem smul_sharpRadiusElement {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (σ : baseGaloisGroup p) :
    σ • sharpRadiusElement p TD vb n = TD.sharp (σ • (iterateFrobeniusEquiv Cb p (n + 2)).symm vb) := by
  unfold sharpRadiusElement
  rw [TD.sharp_equiv]

theorem norm_smul_sharpRadiusElement {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (σ : baseGaloisGroup p) :
    ‖σ • sharpRadiusElement p TD vb n‖ = ‖sharpRadiusElement p TD vb n‖ := by
  rw [smul_sharpRadiusElement, TD.sharp_norm, TD.isom]
  unfold sharpRadiusElement
  rw [TD.sharp_norm]

theorem tilt_untiltCocycle_integral_nullCol {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) (σ : baseGaloisGroup p) :
    (isNullColMatrix (tiltCocycle p U vb σ) ∧ ∀ a b, ‖tiltCocycle p U vb σ a b‖ ≤ 1) ∧
    ∀ n, isNullColMatrix (untiltCocycle p TD U vb n σ) ∧ ∀ a b, ‖untiltCocycle p TD U vb n σ a b‖ ≤ 1 := by
  refine ⟨?_, fun n => ?_⟩
  · rw [tiltCocycle_eq_cocycleActionMatrix]
    exact cocycleActionMatrix_isNullColMatrix (padicIntReduction p Cb) (norm_padicIntReduction_le_one Cb) U vb σ (TD.isom σ vb)
      (norm_pos_iff.1 h0) h1
  · obtain ⟨hc0, hc1⟩ := sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
    rw [untiltCocycle_eq_cocycleActionMatrix]
    exact cocycleActionMatrix_isNullColMatrix (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one U _ σ
      (norm_smul_sharpRadiusElement TD vb n σ) (norm_pos_iff.1 hc0) hc1

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
