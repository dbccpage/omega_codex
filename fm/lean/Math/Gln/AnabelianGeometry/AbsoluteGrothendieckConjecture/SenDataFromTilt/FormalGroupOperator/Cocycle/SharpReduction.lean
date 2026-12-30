import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.MatrixIntegrality

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)

theorem tilt_sharp_zero : TD.sharp 0 = 0 := by
  have := TD.sharp_norm 0
  rw [norm_zero] at this
  exact norm_eq_zero.1 this

theorem tilt_sharp_inv {x : Cb} (hx : x ≠ 0) : TD.sharp x⁻¹ = (TD.sharp x)⁻¹ := by
  have h : TD.sharp x * TD.sharp x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact (eq_inv_of_mul_eq_one_right h)

theorem norm_sharp_natCast_sub_le (m : ℕ) : ‖TD.sharp (m : Cb) - (m : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  induction m with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, tilt_sharp_zero, sub_zero, norm_zero]; exact hp
  | succ m ih =>
    have h1 : ‖TD.sharp ((m : Cb) + 1) - TD.sharp (m : Cb) - TD.sharp 1‖ ≤ (p : ℝ)⁻¹ :=
      TD.sharp_add _ _ (IsUltrametricDist.norm_natCast_le_one Cb m) (by rw [norm_one])
    rw [map_one] at h1
    have e : TD.sharp ((m + 1 : ℕ) : Cb) - ((m + 1 : ℕ) : ℂ_[p]) =
        (TD.sharp ((m : Cb) + 1) - TD.sharp (m : Cb) - 1) + (TD.sharp (m : Cb) - (m : ℂ_[p])) := by
      push_cast; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ih)

theorem iterateFrobeniusEquiv_symm_smul (N : ℕ) (σ : baseGaloisGroup p) (x : Cb) :
    (iterateFrobeniusEquiv Cb p N).symm (σ • x) = σ • (iterateFrobeniusEquiv Cb p N).symm x := by
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← smul_pow',
    ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

end Tilt

theorem padicIntReduction_eq_toZMod_val (Cb : Type) [Field Cb] [CharP Cb p] (x : ℤ_[p]) :
    padicIntReduction p Cb x = ((PadicInt.toZMod x).val : Cb) := by
  unfold padicIntReduction
  rw [RingHom.comp_apply, ← map_natCast (ZMod.castHom (dvd_refl p) Cb), ZMod.natCast_zmod_val]

theorem norm_iota_sub_toZMod_val_le (x : ℤ_[p]) :
    ‖(rankOneBaseCp p).ι x - (((PadicInt.toZMod x).val : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  rw [← map_natCast (rankOneBaseCp p).ι, ← map_sub, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have hm := PadicInt.toZMod_spec x
  rw [ZMod.cast_eq_val] at hm
  have hlt : ‖x - ((PadicInt.toZMod x).val : ℤ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hm
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2 (by simpa using hlt)
  simpa using this

theorem norm_untiltCocycle_sub_sharp_le {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) (n : ℕ) (σ : baseGaloisGroup p) (a b : Fin R × ℕ) :
    ‖untiltCocycle p TD U vb n σ a b -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (tiltCocycle p U vb σ a b))‖ ≤
        (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨hc0, hc1⟩ := sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
  set e := iterateFrobeniusEquiv Cb p (n + 2) with he
  set y := e.symm vb with hy
  have hcn : sharpRadiusElement p TD vb n = TD.sharp y := rfl
  have hy0 : y ≠ 0 := by
    intro h; rw [hcn, h, tilt_sharp_zero, norm_zero] at hc0; exact lt_irrefl _ hc0
  have hsy0 : σ • y ≠ 0 := fun h => hy0 (by simpa using congrArg (σ⁻¹ • ·) h)
  rw [untiltCocycle_eq_cocycleActionMatrix, tiltCocycle_eq_cocycleActionMatrix, cocycleActionMatrix_apply, cocycleActionMatrix_apply]
  set A := cocycleMatrixPadicCoeff U σ a.1 b.1 a.2 b.2 with hA
  rw [padicIntReduction_eq_toZMod_val]
  set m := (PadicInt.toZMod A).val with hm
  have hE : e.symm (vb ^ a.2 * ((σ • vb) ^ b.2)⁻¹ * (m : Cb)) =
      y ^ a.2 * ((σ • y) ^ b.2)⁻¹ * (m : Cb) := by
    rw [map_mul, map_mul, map_pow, map_inv₀, map_pow, iterateFrobeniusEquiv_symm_smul, map_natCast]
  rw [hE, map_mul, map_mul, map_pow, tilt_sharp_inv TD (pow_ne_zero _ hsy0), map_pow,
    TD.sharp_equiv, ← hcn]
  have hsc : ‖σ • sharpRadiusElement p TD vb n‖ = ‖sharpRadiusElement p TD vb n‖ := norm_smul_sharpRadiusElement TD vb n σ
  rcases lt_or_ge a.2 b.2 with hlt | hge
  · have hA0 : A = 0 := cocycleMatrixPadicCoeff_lt U σ a.1 b.1 hlt
    have hm0 : m = 0 := by rw [hm, hA0, map_zero, ZMod.val_zero]
    rw [hA0, hm0, map_zero, Nat.cast_zero, tilt_sharp_zero, mul_zero, mul_zero, sub_zero,
      norm_zero]
    exact hp
  · have e1 : sharpRadiusElement p TD vb n ^ a.2 * ((σ • sharpRadiusElement p TD vb n) ^ b.2)⁻¹ * (rankOneBaseCp p).ι A -
        sharpRadiusElement p TD vb n ^ a.2 * ((σ • sharpRadiusElement p TD vb n) ^ b.2)⁻¹ * TD.sharp (m : Cb) =
        sharpRadiusElement p TD vb n ^ a.2 * ((σ • sharpRadiusElement p TD vb n) ^ b.2)⁻¹ *
          ((rankOneBaseCp p).ι A - TD.sharp (m : Cb)) := by ring
    refine (le_of_eq (congrArg (fun x => ‖x‖) e1)).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsc]
    have hk : ‖sharpRadiusElement p TD vb n‖ ^ a.2 * (‖sharpRadiusElement p TD vb n‖ ^ b.2)⁻¹ ≤ 1 := by
      rw [← pow_sub₀ _ hc0.ne' hge]
      exact pow_le_one₀ (norm_nonneg _) hc1.le
    have hd : ‖(rankOneBaseCp p).ι A - TD.sharp (m : Cb)‖ ≤ (p : ℝ)⁻¹ := by
      have e2 : (rankOneBaseCp p).ι A - TD.sharp (m : Cb) =
          ((rankOneBaseCp p).ι A - (m : ℂ_[p])) + -(TD.sharp (m : Cb) - (m : ℂ_[p])) := by ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_iota_sub_toZMod_val_le A) ?_)
      rw [norm_neg]; exact norm_sharp_natCast_sub_le TD m
    calc _ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul hk hd (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ := one_mul _

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
