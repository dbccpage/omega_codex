import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.ActionMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Matrices

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

section Gen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]

theorem twistedSubstMatrix_le (ι : ℤ_[p] →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v : K) (σ : padicInertiaSubgroup p)
    (hsv : ‖σ • v‖ = ‖v‖) (hv : v ≠ 0) (x y : Fin R × (Fin h →₀ ℕ)) :
    ‖twistedSubstMatrix ι a U v σ x y‖ ≤ ‖v‖ ^ (x.2.degree - y.2.degree) := by
  rcases lt_or_ge x.2.degree y.2.degree with hlt | hge
  · rw [twistedSubstMatrix_lt ι a U v σ hlt, norm_zero]
    positivity
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    unfold twistedSubstMatrix
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsv]
    have e : ‖v‖ ^ x.2.degree = ‖v‖ ^ (x.2.degree - y.2.degree) * ‖v‖ ^ y.2.degree := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    rw [e, mul_inv_cancel_right₀ (pow_pos hv0 _).ne']
    exact mul_le_of_le_one_right (by positivity) (hι _)

theorem deg_cofinite :
    Tendsto (fun x : Fin R × (Fin h →₀ ℕ) => x.2.degree) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
  refine Set.Finite.subset ((Set.finite_univ (α := Fin R)).prod (exponentBoxIic (m := h) n).finite_toSet) ?_
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact ⟨Set.mem_univ _, mem_exponentBoxIic_of_degree_le hx.le⟩

theorem tendsto_pow_degree_sub_cofinite {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℕ) :
    Tendsto (fun x : Fin R × (Fin h →₀ ℕ) => r ^ (x.2.degree - k)) cofinite (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => r ^ (n - k)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_sub_atTop_nat k)
  exact h2.comp deg_cofinite

theorem twistedSubstMatrix_isMat (ι : ℤ_[p] →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v : K) (σ : padicInertiaSubgroup p)
    (hsv : ‖σ • v‖ = ‖v‖) (hv : v ≠ 0) (hv1 : ‖v‖ < 1) :
    isNullColMatrix (twistedSubstMatrix ι a U v σ) ∧ ∀ x y, ‖twistedSubstMatrix ι a U v σ x y‖ ≤ 1 := by
  have hle : ∀ x y, ‖twistedSubstMatrix ι a U v σ x y‖ ≤ 1 := fun x y =>
    (twistedSubstMatrix_le ι hι a U v σ hsv hv x y).trans (pow_le_one₀ (norm_nonneg _) hv1.le)
  refine ⟨⟨⟨1, hle⟩, fun y => ?_⟩, hle⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => twistedSubstMatrix_le ι hι a U v σ hsv hv x y)
    (tendsto_pow_degree_sub_cofinite (norm_nonneg _) hv1 y.2.degree)

end Gen

variable (p)

def tiltCocycleMatrix {Cb : Type} [NormedField Cb] [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb) :
    baseGaloisGroup p → Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → Cb :=
  twistedSubstMatrix (padicIntReduction p Cb) a U vb

def untiltCocycleMatrix {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
    [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb) (n : ℕ) :
    baseGaloisGroup p → Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p] :=
  twistedSubstMatrix (rankOneBaseCp p).ι a U (sharpRadiusElement p TD vb n)

variable {p}

theorem untiltCocycleMatrix_apply {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb) (n : ℕ) (σ : baseGaloisGroup p)
    (x y : Fin R × (Fin h →₀ ℕ)) :
    untiltCocycleMatrix p TD a U vb n σ x y =
      sharpRadiusElement p TD vb n ^ x.2.degree * ((σ • sharpRadiusElement p TD vb n) ^ y.2.degree)⁻¹ *
        (rankOneBaseCp p).ι (coeff x.2 (U σ x.1 y.1 * ∏ k, galoisSubstSeries p a σ k ^ y.2 k)) := rfl

theorem tiltCocycleMatrix_apply {Cb : Type} [NormedField Cb] [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb) (σ : baseGaloisGroup p)
    (x y : Fin R × (Fin h →₀ ℕ)) :
    tiltCocycleMatrix p a U vb σ x y =
      vb ^ x.2.degree * ((σ • vb) ^ y.2.degree)⁻¹ *
        padicIntReduction p Cb (coeff x.2 (U σ x.1 y.1 * ∏ k, galoisSubstSeries p a σ k ^ y.2 k)) := rfl

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)

theorem tilt_untilt_cocycleMatrix_integral (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) (σ : baseGaloisGroup p) :
    (isNullColMatrix (tiltCocycleMatrix p a U vb σ) ∧ ∀ x y, ‖tiltCocycleMatrix p a U vb σ x y‖ ≤ 1) ∧
    ∀ n, isNullColMatrix (untiltCocycleMatrix p TD a U vb n σ) ∧ ∀ x y, ‖untiltCocycleMatrix p TD a U vb n σ x y‖ ≤ 1 := by
  refine ⟨?_, fun n => ?_⟩
  · exact twistedSubstMatrix_isMat (padicIntReduction p Cb) (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_padicIntReduction_le_one Cb) a U vb σ (TD.isom σ vb)
      (norm_pos_iff.1 h0) h1
  · obtain ⟨hc0, hc1⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
    exact twistedSubstMatrix_isMat (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one a U _ σ
      (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_smul_sharpRadiusElement TD vb n σ) (norm_pos_iff.1 hc0) hc1

theorem cocycleMatrix_mul (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (H : Subgroup (padicInertiaSubgroup p))
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (hU : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    (vb : Cb) (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    (∀ σ ∈ H, ∀ τ ∈ H, tiltCocycleMatrix p a U vb (σ * τ) =
      tsumMatrixMul (tiltCocycleMatrix p a U vb σ) (fun x y => σ • tiltCocycleMatrix p a U vb τ x y)) ∧
    ∀ n, ∀ σ ∈ H, ∀ τ ∈ H, untiltCocycleMatrix p TD a U vb n (σ * τ) =
      tsumMatrixMul (untiltCocycleMatrix p TD a U vb n σ) (fun x y => σ • untiltCocycleMatrix p TD a U vb n τ x y) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun n σ hσ τ hτ => ?_⟩
  · exact twistedSubstMatrix_mul (padicIntReduction p Cb) (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.smul_padicIntReduction Cb) a U vb (norm_pos_iff.1 h0)
      (ha σ hσ τ hτ) (hU σ hσ τ hτ)
  · obtain ⟨hc0, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
    exact twistedSubstMatrix_mul (rankOneBaseCp p).ι (fun σ x => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x) a U _
      (norm_pos_iff.1 hc0) (ha σ hσ τ hτ) (hU σ hσ τ hτ)

theorem untiltCocycleMatrix_sub_sharp_le (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) (n : ℕ) (σ : baseGaloisGroup p) (x y : Fin R × (Fin h →₀ ℕ)) :
    ‖untiltCocycleMatrix p TD a U vb n σ x y -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (tiltCocycleMatrix p a U vb σ x y))‖ ≤
        (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨hc0, hc1⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
  set e := iterateFrobeniusEquiv Cb p (n + 2) with he
  set yy := e.symm vb with hy
  have hcn : sharpRadiusElement p TD vb n = TD.sharp yy := rfl
  have hy0 : yy ≠ 0 := by
    intro hh; rw [hcn, hh, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_zero, norm_zero] at hc0; exact lt_irrefl _ hc0
  have hsy0 : σ • yy ≠ 0 := fun hh => hy0 (by simpa using congrArg (σ⁻¹ • ·) hh)
  rw [untiltCocycleMatrix_apply, tiltCocycleMatrix_apply]
  set A := coeff x.2 (U σ x.1 y.1 * ∏ k, galoisSubstSeries p a σ k ^ y.2 k) with hA
  rw [AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.padicIntReduction_eq_toZMod_val]
  set m := (PadicInt.toZMod A).val with hm
  have hE : e.symm (vb ^ x.2.degree * ((σ • vb) ^ y.2.degree)⁻¹ * (m : Cb)) =
      yy ^ x.2.degree * ((σ • yy) ^ y.2.degree)⁻¹ * (m : Cb) := by
    rw [map_mul, map_mul, map_pow, map_inv₀, map_pow, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iterateFrobeniusEquiv_symm_smul, map_natCast]
  rw [hE, map_mul, map_mul, map_pow, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_inv TD (pow_ne_zero _ hsy0), map_pow,
    TD.sharp_equiv, ← hcn]
  have hsc : ‖σ • sharpRadiusElement p TD vb n‖ = ‖sharpRadiusElement p TD vb n‖ :=
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_smul_sharpRadiusElement TD vb n σ
  rcases lt_or_ge x.2.degree y.2.degree with hlt | hge
  · have hA0 : A = 0 := twistedSubstEntryCoeff_lt a U σ x.1 y.1 hlt
    have hm0 : m = 0 := by rw [hm, hA0, map_zero, ZMod.val_zero]
    rw [hA0, hm0, map_zero, Nat.cast_zero, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_zero]
    simp
  · have e1 : sharpRadiusElement p TD vb n ^ x.2.degree * ((σ • sharpRadiusElement p TD vb n) ^ y.2.degree)⁻¹ *
          (rankOneBaseCp p).ι A -
        sharpRadiusElement p TD vb n ^ x.2.degree * ((σ • sharpRadiusElement p TD vb n) ^ y.2.degree)⁻¹ *
          TD.sharp (m : Cb) =
        sharpRadiusElement p TD vb n ^ x.2.degree * ((σ • sharpRadiusElement p TD vb n) ^ y.2.degree)⁻¹ *
          ((rankOneBaseCp p).ι A - TD.sharp (m : Cb)) := by ring
    refine (le_of_eq (congrArg (fun z => ‖z‖) e1)).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsc]
    have hk : ‖sharpRadiusElement p TD vb n‖ ^ x.2.degree * (‖sharpRadiusElement p TD vb n‖ ^ y.2.degree)⁻¹ ≤ 1 := by
      rw [← pow_sub₀ _ hc0.ne' hge]
      exact pow_le_one₀ (norm_nonneg _) hc1.le
    have hd : ‖(rankOneBaseCp p).ι A - TD.sharp (m : Cb)‖ ≤ (p : ℝ)⁻¹ := by
      have e2 : (rankOneBaseCp p).ι A - TD.sharp (m : Cb) =
          ((rankOneBaseCp p).ι A - (m : ℂ_[p])) + -(TD.sharp (m : Cb) - (m : ℂ_[p])) := by ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_iota_sub_toZMod_val_le A) ?_)
      rw [norm_neg]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_sharp_natCast_sub_le TD m
    calc _ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul hk hd (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ := one_mul _

end Tilt

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
