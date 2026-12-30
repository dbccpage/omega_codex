import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntertwiningOperator
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {I J : Type} {L : J → I → ℂ_[p]} {C : ℝ}

theorem Lop_diff [Fintype J] [Nonempty I] {H H1 H2 : Subgroup (padicInertiaSubgroup p)}
    {V : padicInertiaSubgroup p → I → I → ℂ_[p]} {V' : padicInertiaSubgroup p → J → J → ℂ_[p]} (hL : ∀ j i, ‖L j i‖ ≤ C)
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (h2 : H ≤ H2)
    (hV : ∀ σ ∈ H, isNullColMatrix (V σ) ∧
      ∀ j i, ∑' i', L j i' * V σ i' i = ∑ j', V' σ j j' * σ • L j' i)
    {u w : I → ℂ_[p]} (hu : tendstoZeroCofinite p u) (hd : hasSenDerivAt p H1 V u w) :
    hasSenDerivAt p H2 V' (boundedMatrixOperator p L u) (boundedMatrixOperator p L w) := by
  obtain ⟨hw, Hv, hvo, -, hvf, hvt⟩ := hd
  have hL' : ∀ j i, ‖L j i‖ ≤ max C 0 := fun j i => le_max_of_le_left (hL j i)
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hv ⊓ H, ?_, inf_le_right.trans h2, fun σ hσ hχ => ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hvo.inter hHo
  · obtain ⟨hσv, hσH⟩ := Subgroup.mem_inf.1 hσ
    rw [Lop_rho hL hV hσH hu, hvf σ hσv hχ]
  · have t1 : Tendsto (fun σ => vectorSupNorm p (fun i =>
        (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ u i - u i) - w i))
        (𝓝[{σ | σ ∈ Hv ⊓ H ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0) :=
      hvt.mono_left (nhdsWithin_mono _ fun σ h => ⟨(Subgroup.mem_inf.1 h.1).1, h.2⟩)
    have t2 := t1.const_mul (max C 0)
    rw [mul_zero] at t2
    refine squeeze_zero' (Eventually.of_forall fun σ => op_vnorm_nonneg _) ?_ t2
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    have hσH : σ ∈ H := (Subgroup.mem_inf.1 hσ.1).2
    have hru : tendstoZeroCofinite p (semilinearMatrixAction p V σ u) :=
      (op_app_c0 (hV σ hσH).1 (smul_tendsto σ hu)).1
    have hq : tendstoZeroCofinite p ((cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p V σ u - u) - w) :=
      op_c0_sub (op_c0_smul _ (op_c0_sub hru hu)) hw
    have e : (fun j => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V' σ (boundedMatrixOperator p L u) j - boundedMatrixOperator p L u j) -
        boundedMatrixOperator p L w j) = boundedMatrixOperator p L ((cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p V σ u - u) - w) := by
      rw [Lop_sub hL (op_c0_smul _ (op_c0_sub hru hu)) hw, boundedMatrixOperator_smul,
        Lop_sub hL hru hu, ← Lop_rho hL hV hσH hu]
      rfl
    rw [e]
    exact op_vnorm_le (mul_nonneg (le_max_right _ _) (op_vnorm_nonneg _))
      fun j => norm_boundedMatrixOperator_le hL' (le_max_right _ _) hq j

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
