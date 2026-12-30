import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.MatrixEntries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.Main
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
  {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}

theorem co_modp (TD : CyclotomicTiltData p Cb) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
    (μ : F → List (Fin R) → ℤ_[p]) (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (vb : Cb)
    (hv0 : 0 < ‖vb‖) (hv1 : ‖vb‖ < 1) (n : ℕ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0)
    (i j : List (Fin R)) :
    ‖ScaledWordBasisMatrix p (rankOneBaseCp p).ι (sharpRadiusElement p TD vb n) ρ b μ σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (ScaledWordBasisMatrix p (padicIntReduction p Cb) vb ρ b μ σ i j))‖ ≤
        (p : ℝ)⁻¹ := by
  obtain ⟨hc0, hc1⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1
  set e := iterateFrobeniusEquiv Cb p (n + 2) with he
  set yy := e.symm vb with hy
  have hcn : sharpRadiusElement p TD vb n = TD.sharp yy := rfl
  have hy0 : yy ≠ 0 := by
    intro hh; rw [hcn, hh, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_zero, norm_zero] at hc0; exact lt_irrefl _ hc0
  have hsy0 : σ • yy ≠ 0 := fun hh => hy0 (by simpa using congrArg (σ⁻¹ • ·) hh)
  rw [scaledWordBasisMatrix_eq_of_mem p _ _ ρ b μ σ hσ, scaledWordBasisMatrix_eq_of_mem p _ _ ρ b μ σ hσ]
  simp only [co_E]
  set A := AA p b μ (ρ ⟨σ, hσ⟩) i j with hA
  rw [AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.padicIntReduction_eq_toZMod_val]
  set m := (PadicInt.toZMod A).val with hm
  have hE : e.symm ((m : Cb) * vb ^ i.length / (σ • vb) ^ j.length) =
      (m : Cb) * yy ^ i.length * ((σ • yy) ^ j.length)⁻¹ := by
    rw [map_div₀, map_mul, map_pow, map_pow, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iterateFrobeniusEquiv_symm_smul, map_natCast, div_eq_mul_inv]
  rw [hE, map_mul, map_mul, map_pow, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_inv TD (pow_ne_zero _ hsy0), map_pow,
    TD.sharp_equiv, ← hcn]
  have hsc : ‖σ • sharpRadiusElement p TD vb n‖ = ‖sharpRadiusElement p TD vb n‖ :=
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_smul_sharpRadiusElement TD vb n σ
  rcases lt_or_ge i.length j.length with hlt | hge
  · have hA0 : A = 0 := co_A_lt p h0 hM _ i j hlt
    have hm0 : m = 0 := by rw [hm, hA0, map_zero, ZMod.val_zero]
    rw [hA0, hm0, Nat.cast_zero, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tilt_sharp_zero]
    simp
  · have e1 : (rankOneBaseCp p).ι A * sharpRadiusElement p TD vb n ^ i.length / (σ • sharpRadiusElement p TD vb n) ^ j.length -
        TD.sharp (m : Cb) * sharpRadiusElement p TD vb n ^ i.length * ((σ • sharpRadiusElement p TD vb n) ^ j.length)⁻¹ =
        ((rankOneBaseCp p).ι A - TD.sharp (m : Cb)) *
          (sharpRadiusElement p TD vb n ^ i.length * ((σ • sharpRadiusElement p TD vb n) ^ j.length)⁻¹) := by ring
    refine (le_of_eq (congrArg (fun z => ‖z‖) e1)).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsc]
    have hk : ‖sharpRadiusElement p TD vb n‖ ^ i.length * (‖sharpRadiusElement p TD vb n‖ ^ j.length)⁻¹ ≤ 1 := by
      rw [← pow_sub₀ _ hc0.ne' hge]
      exact pow_le_one₀ (norm_nonneg _) hc1.le
    have hd : ‖(rankOneBaseCp p).ι A - TD.sharp (m : Cb)‖ ≤ (p : ℝ)⁻¹ := by
      have e2 : (rankOneBaseCp p).ι A - TD.sharp (m : Cb) =
          ((rankOneBaseCp p).ι A - (m : ℂ_[p])) + -(TD.sharp (m : Cb) - (m : ℂ_[p])) := by ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_iota_sub_toZMod_val_le A) ?_)
      rw [norm_neg]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_sharp_natCast_sub_le TD m
    calc _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hd hk (by positivity) (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
