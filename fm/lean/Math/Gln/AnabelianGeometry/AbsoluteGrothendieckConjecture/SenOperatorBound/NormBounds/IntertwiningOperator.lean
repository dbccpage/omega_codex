import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntegralEntries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.FamilySums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def boundedMatrixOperator {I J : Type} (L : J → I → ℂ_[p]) (u : I → ℂ_[p]) : J → ℂ_[p] := fun j => ∑' i, L j i * u i

variable {p}
variable {I J : Type} {L : J → I → ℂ_[p]} {C : ℝ}

theorem Lop_summable (hL : ∀ j i, ‖L j i‖ ≤ C) {u : I → ℂ_[p]} (hu : tendstoZeroCofinite p u) (j : J) :
    Summable fun i => L j i * u i :=
  (summable_mul_of_tendsto_zero_of_bounded hu (hL j)).congr fun i => mul_comm _ _

theorem boundedMatrixOperator_add (hL : ∀ j i, ‖L j i‖ ≤ C) {u v : I → ℂ_[p]} (hu : tendstoZeroCofinite p u)
    (hv : tendstoZeroCofinite p v) : boundedMatrixOperator p L (u + v) = boundedMatrixOperator p L u + boundedMatrixOperator p L v := by
  funext j
  simp only [boundedMatrixOperator, Pi.add_apply, mul_add]
  exact (Lop_summable hL hu j).tsum_add (Lop_summable hL hv j)

theorem Lop_sub (hL : ∀ j i, ‖L j i‖ ≤ C) {u v : I → ℂ_[p]} (hu : tendstoZeroCofinite p u)
    (hv : tendstoZeroCofinite p v) : boundedMatrixOperator p L (u - v) = boundedMatrixOperator p L u - boundedMatrixOperator p L v := by
  funext j
  simp only [boundedMatrixOperator, Pi.sub_apply, mul_sub]
  exact (Lop_summable hL hu j).tsum_sub (Lop_summable hL hv j)

theorem boundedMatrixOperator_smul (a : ℂ_[p]) (u : I → ℂ_[p]) : boundedMatrixOperator p L (a • u) = a • boundedMatrixOperator p L u := by
  funext j
  simp only [boundedMatrixOperator, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by ring

theorem norm_boundedMatrixOperator_le (hL : ∀ j i, ‖L j i‖ ≤ C) (hC : 0 ≤ C) {u : I → ℂ_[p]} (hu : tendstoZeroCofinite p u) (j : J) :
    ‖boundedMatrixOperator p L u j‖ ≤ C * vectorSupNorm p u :=
  ultrametric_norm_tsum_le_of_forall_le₂ _ (mul_nonneg hC (op_vnorm_nonneg u)) fun i => by
    rw [norm_mul]
    exact mul_le_mul (hL j i) (op_le_vnorm hu i) (norm_nonneg _) hC

theorem Lop_rho [Fintype J] {H : Subgroup (padicInertiaSubgroup p)} {V : padicInertiaSubgroup p → I → I → ℂ_[p]}
    {V' : padicInertiaSubgroup p → J → J → ℂ_[p]} (hL : ∀ j i, ‖L j i‖ ≤ C)
    (hV : ∀ σ ∈ H, isNullColMatrix (V σ) ∧
      ∀ j i, ∑' i', L j i' * V σ i' i = ∑ j', V' σ j j' * σ • L j' i)
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) {v : I → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    semilinearMatrixAction p V' σ (boundedMatrixOperator p L v) = boundedMatrixOperator p L (semilinearMatrixAction p V σ v) := by
  obtain ⟨hVm, hVe⟩ := hV σ hσ
  have hL' : ∀ j i, ‖L j i‖ ≤ max C 0 := fun j i => le_max_of_le_left (hL j i)
  obtain ⟨CV, hCV0, hCV⟩ := isNullColMatrix_exists_bound hVm
  have hsv : Tendsto (fun i => σ • v i) cofinite (𝓝 0) := smul_tendsto σ hv
  have hsumσ : ∀ j', Summable fun i => σ • L j' i * σ • v i := fun j' =>
    (summable_mul_of_tendsto_zero_of_bounded hsv (C := max C 0) (fun i => by rw [norm_baseGaloisGroup_smul]; exact hL' j' i)).congr
      fun i => mul_comm _ _
  funext j
  have e1 : ∀ j', σ • boundedMatrixOperator p L v j' = ∑' i, σ • L j' i * σ • v i := fun j' => by
    rw [boundedMatrixOperator, baseGaloisGroup_smul_tsum σ (Lop_summable hL hv j')]
    exact tsum_congr fun i => (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ).map_mul _ _
  have hl : semilinearMatrixAction p V' σ (boundedMatrixOperator p L v) j = ∑' i, (∑ j', V' σ j j' * σ • L j' i) * σ • v i := by
    rw [rho_def, tsum_fintype]
    calc ∑ j', V' σ j j' * σ • boundedMatrixOperator p L v j'
        = ∑ j', ∑' i, V' σ j j' * (σ • L j' i * σ • v i) :=
          Finset.sum_congr rfl fun j' _ => by rw [e1 j', tsum_mul_left]
      _ = ∑' i, ∑ j', V' σ j j' * (σ • L j' i * σ • v i) :=
          (Summable.tsum_finsetSum fun j' _ => (hsumσ j').mul_left _).symm
      _ = _ := tsum_congr fun i => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j' _ => by ring
  have hr : boundedMatrixOperator p L (semilinearMatrixAction p V σ v) j = ∑' i, (∑' i', L j i' * V σ i' i) * σ • v i := by
    have ht : Tendsto (fun x : I × I => L j x.1 * (σ • v x.2 * V σ x.1 x.2)) cofinite (𝓝 0) :=
      prod_tendsto (K := L j) (c := fun i => σ • v i) (G := fun b a => V σ a b)
        (le_max_right C 0) (hL' j) hsv hCV0 (fun b a => hCV a b) (fun b => hVm.2 b)
    simp only [boundedMatrixOperator, rho_def]
    calc ∑' i', L j i' * ∑' i, V σ i' i * σ • v i
        = ∑' i', ∑' i, L j i' * (σ • v i * V σ i' i) :=
          tsum_congr fun i' => by rw [← tsum_mul_left]; exact tsum_congr fun i => by ring
      _ = ∑' i, ∑' i', L j i' * (σ • v i * V σ i' i) :=
          (tsum_comm_of_tendsto_cofinite_zero (fun i' i => L j i' * (σ • v i * V σ i' i)) ht).symm
      _ = _ := tsum_congr fun i => by rw [← tsum_mul_right]; exact tsum_congr fun i' => by ring
  rw [hl, hr]
  exact tsum_congr fun i => by rw [hVe j i]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
