import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cyclotomicCharPow_zero (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 0 = 1 := by
  simp [cyclotomicCharPow]

theorem chi_pow_eq_cyclotomicCharPow (σ : padicInertiaSubgroup p) (n : ℕ) : chi p (σ : padicAbsGaloisGroup p) ^ n = cyclotomicCharPow p σ n := by
  rw [cyclotomicCharPow, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  rfl

theorem chi_inertia_ne_zero₂ (σ : padicInertiaSubgroup p) : chi p (σ : padicAbsGaloisGroup p) ≠ 0 := by
  intro h
  have h1 := chiPow_add (p := p) σ 1 (-1)
  rw [← pow_one (chi p (σ : padicAbsGaloisGroup p)), chi_pow_eq_cyclotomicCharPow] at h
  simp only [Nat.cast_one] at h
  rw [h, zero_mul, add_neg_cancel] at h1
  simp [cyclotomicCharPow] at h1

theorem cyclotomicCharPow_neg_one_mul_chi (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ (-1) * chi p (σ : padicAbsGaloisGroup p) = 1 := by
  rw [← pow_one (chi p (σ : padicAbsGaloisGroup p)), chi_pow_eq_cyclotomicCharPow, chiPow_add]
  simp [cyclotomicCharPow]

theorem fix_chi (σ τ : padicInertiaSubgroup p) (n : ℕ) : τ • chi p (σ : padicAbsGaloisGroup p) ^ n = chi p (σ : padicAbsGaloisGroup p) ^ n := by
  rw [chi_pow_eq_cyclotomicCharPow]
  exact AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix _ τ _

theorem tate_eq_zero_of_weight_ne_zero (hp : 3 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {k : ℤ}
    (hk : k ≠ 0) {z : ℂ_[p]} (hz : ∀ σ ∈ H, cyclotomicCharPow p σ k * (σ • z) = z) : z = 0 :=
  AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds (by omega) H k z hH hk hz

theorem le_span_fixed_vectors_of_stable₂ {n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (W : Submodule ℂ_[p] (Fin n → ℂ_[p]))
    (hst : ∀ σ ∈ H, ∀ f ∈ W, (fun y => σ • f y) ∈ W) :
    W ≤ Submodule.span ℂ_[p] {f | f ∈ W ∧ ∀ σ ∈ H, ∀ y, σ • f y = f y} := by
  classical
  have hWS : W ≤ WeightFunctionSpan p (fun _ => id) H {0} := by
    intro f _
    rw [pi_eq_sum_univ f]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl, ?_⟩)
    intro σ _ y
    rw [cyclotomicCharPow_zero, one_mul]
    simp only [id]
    beta_reduce
    split_ifs
    · exact (smul_one σ).symm
    · exact (smul_zero σ).symm
  obtain ⟨m, f, k, hk, _, hsp⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.stableSubspaceWeightBasis_holds p (Fin n) (fun _ => id) H {0} W inferInstance hWS
    (fun σ hσ g hg => hst σ⁻¹ (H.inv_mem hσ) g hg)
  rw [← hsp]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Submodule.subset_span ⟨i, rfl⟩, fun σ hσ y => ?_⟩
  have h := (hk i).2 σ hσ y
  rw [(hk i).1, cyclotomicCharPow_zero, one_mul] at h
  exact h.symm

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
