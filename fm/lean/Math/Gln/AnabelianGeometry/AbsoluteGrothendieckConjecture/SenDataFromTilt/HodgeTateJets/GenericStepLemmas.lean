import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.JetRelations

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology
  Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Vec

variable {N : Type} [Fintype N] [DecidableEq N]

theorem norm_mulVec_le_sum_norm_mul₂ (A : Matrix N N ℂ_[p]) (y : N → ℂ_[p]) (B : ℝ) (hB : ∀ j, ‖y j‖ ≤ B)
    (i : N) : ‖(A *ᵥ y) i‖ ≤ (∑ j, ‖A i j‖) * B := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)

theorem inertia_smul_mulVec (σ : padicInertiaSubgroup p) (A : Matrix N N ℂ_[p]) (y : N → ℂ_[p]) :
    (fun i => σ • (A *ᵥ y) i) = A.map (fun x => σ • x) *ᵥ (fun j => σ • y j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ j, A i j * y j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  rfl

end Vec

section Pi

variable {R : ℕ} {N : Type} {r : ℝ} (π : (Fin R → (rankOneBaseCp p).PS) → N → ℂ_[p])
  (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) → π (v + v') = π v + π v')
  (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)

include hadd in
theorem tateAlgebra_quotientMap_sub (v v' : Fin R → (rankOneBaseCp p).PS)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r)
    (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) : π (v - v') = π v - π v' := by
  have h := hadd (v - v') v' (fun i => sub_mem (hv i) (hv' i)) hv'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

include hsmul in
theorem tateAlgebra_quotientMap_zero : π 0 = 0 := by
  have h := hsmul 0 0 (fun _ => zero_mem _)
  rw [zero_smul] at h
  rw [← h]
  congr 1
  funext i
  simp

include hadd hsmul in
theorem tateAlgebra_quotientMap_sum_C_mul {ι : Type*} (s : Finset ι) (a : ι → ℂ_[p]) (u : ι → Fin R → (rankOneBaseCp p).PS)
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) :
    π (fun i => ∑ l ∈ s, MvPowerSeries.C (a l) * u l i) = ∑ l ∈ s, a l • π (u l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tateAlgebra_quotientMap_zero π hsmul
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    have e : (fun i => MvPowerSeries.C (a l) * u l i + ∑ x ∈ s, MvPowerSeries.C (a x) * u x i) =
        (fun i => MvPowerSeries.C (a l) * u l i) + fun i => ∑ x ∈ s, MvPowerSeries.C (a x) * u x i :=
      rfl
    rw [e, hadd _ _ (fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hu l i))
      (fun i => Subring.sum_mem _ fun x _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hu x i)), hsmul _ _ (hu l), ih]

end Pi

end

end AbsoluteGrothendieck.SenDataFromTilt.J
