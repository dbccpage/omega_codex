import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.KernelStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.AbelianizationFactoring
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

namespace AbsoluteGrothendieck.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_one_coeff_eq_zero_of_weight_zero (hp : p ≠ 2) {X : Type} (a : padicInertiaSubgroup p → X → X) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {m : ℕ} (x : Fin m → X → ℂ_[p]) (k : Fin m → ℤ)
    (hx : ∀ i, SenOperatorOnFunctions.WtA p a H (k i) (x i)) (hli : LinearIndependent ℂ_[p] x) (c : Fin m → ℂ_[p])
    (hφ : SenOperatorOnFunctions.WtA p a H 0 (∑ i, c i • x i)) (j : Fin m) (hj : k j = 1) : c j = 0 := by
  have key : ∀ σ ∈ H, (σ⁻¹ • c j) * cyclotomicCharPow p σ (k j) = c j := by
    intro σ hσ
    have hlin : ∑ j, ((σ⁻¹ • c j) * cyclotomicCharPow p σ (k j) - c j) • x j = 0 := by
      funext y
      have h1 := hφ σ hσ y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cl_chi_zero, one_mul] at h1
      have hx' : ∀ j y, x j (a σ y) = cyclotomicCharPow p σ (k j) * (σ • x j y) := fun j => hx j σ hσ
      simp only [hx'] at h1
      have h2 : σ⁻¹ • ∑ j, c j * (cyclotomicCharPow p σ (k j) * (σ • x j y)) = σ⁻¹ • (σ • ∑ j, c j * x j y) := by
        rw [h1]
      rw [cl_inv_smul_smul, cl_smul_sum] at h2
      simp only [cl_smul_mul, cl_fix_chi, cl_inv_smul_smul] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
        mul_assoc]
      rw [h2, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hlin j)
  refine SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp H (-1) (c j) hH (by norm_num) fun σ hσ => ?_
  have h := congrArg (σ • ·) (key σ hσ)
  simp only [cl_smul_mul, cl_smul_inv_smul, cl_fix_chi, hj] at h
  rw [← h, mul_comm (c j), ← mul_assoc]
  have : cyclotomicCharPow p σ (-1) * cyclotomicCharPow p σ 1 = 1 := by
    simp only [cyclotomicCharPow]
    rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add]
    simp
  rw [this, one_mul]

theorem weight_one_zero_split_and_disjoint (X : Ctx p) (M : L0.Mod X) :
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1), φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    Disjoint (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1)) (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) := by
  have hG := X.hyp.1
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := cl_basis p X.ρ hG.2.2.1 hG.2.2.2.2.2 X.w01 M.ex.1 M.ex.2.1
  have hmem : ∀ i, x i ∈ HomsOfWeight₂ p X.ρ M.V (w i) := fun i => ⟨H, hHo, hH0, (hx i).2⟩
  constructor
  · intro φ hφ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφ)
    refine ⟨∑ i, if w i = 1 then c i • x i else 0, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
    · split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (h ▸ hmem i))
      · exact zero_mem _
    · rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      split_ifs with h
      · rw [sub_self]
        exact zero_mem _
      · rw [sub_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ((hx i).1.resolve_right h ▸ hmem i))
  · have hd := hli.disjoint_span_image (s := {i | w i = 1}) (t := {i | w i = 0})
      (Set.disjoint_left.2 fun i h1 h0 => by simp only [Set.mem_ofPred_eq] at h1 h0; omega)
    refine hd.mono (Submodule.span_le.2 fun φ hφ => ?_) (Submodule.span_le.2 fun φ hφ => ?_)
    · obtain ⟨c, h0, rfl⟩ := weight_one_hom_eq_sum_basis p X.ρ SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hG.1 hHo hH0 hK hx hsp hli φ hφ
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · rw [h0 i h, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
    · obtain ⟨H', hH'o, -, hφe⟩ := hφ
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφe.1)
      have hle : H ⊓ H' ≤ H := inf_le_left
      have hK2 := cl_keeps_mono p X.ρ hle hK
      have hH2o : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]; exact hHo.inter hH'o
      have hxw := fun j => weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ hle (hx j).2)
      have hφw : SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) (H ⊓ H') 0 (∑ i, c i • x i) := by
        rw [hc]; exact weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ inf_le_right hφe)
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
      · rw [weight_one_coeff_eq_zero_of_weight_zero hG.1 _ hH2o x w hxw hli c hφw i h, zero_smul]
        exact zero_mem _

end
end AbsoluteGrothendieck.LevelTower.Dc
