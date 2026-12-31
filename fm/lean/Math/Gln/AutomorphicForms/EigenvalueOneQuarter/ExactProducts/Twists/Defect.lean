import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DegreeFamilies
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.KroneckerRowNorms

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule NumberField IsDedekindDomain
  Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K] {ε n κ ρ : Type} [Fintype ε] [Fintype n] [Fintype κ]
  [Fintype ρ]

namespace Family

variable (X : Family K)

theorem defect_mono {P P' : Finset (HeightOneSpectrum (𝓞 K))} (le : P ⊆ P') {v : Matrix ρ κ (𝓞 K)}
    (hv : v.mulVec.Surjective) (p) : X.defect P v p ≤ X.defect P' v p :=
  Finset.sum_le_sum_of_subset_of_nonneg le fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (X.le 𝔭 hv p))

theorem defect_nonneg (P) {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) (p) :
    0 ≤ X.defect P v p :=
  Finset.sum_nonneg fun 𝔭 _ => mul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (X.le 𝔭 hv p))

theorem defect_le_defect_smul (P) {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) {c : ℝ≥0}
    (hc : 1 ≤ c) (p) : X.defect P v p ≤ X.defect P v (c • p) :=
  Finset.sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_smul (X.convex 𝔭) (mulVec_surjective_map _ hv) (J := X.J (v.mapAlgebraMap K))
      (X.thin.homogeneous (mulVec_surjective_map _ hv)) (X.le 𝔭 hv) hc p)
    𝔭.normalizedLogNorm_pos.le

open Label in
theorem defect_eq_zero (P) {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective)
    (degenerate : card ρ = 0 ∨ card ρ = card κ) (p) : X.defect P v p = 0 := by
  refine Finset.sum_eq_zero fun 𝔭 _ => mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
  rcases degenerate with zero | eq
  · have := Fintype.card_eq_zero_iff.1 zero
    exact (X.thin.toIsConvexDegree.toIsLogVolume.of_isEmpty _ p).trans
      ((X.convex 𝔭).toIsLogVolume.of_isEmpty _ p).symm
  · exact (apply_of_card_eq X.thin.toIsConvexDegree (mulVec_surjective_map _ hv) eq p).trans
      (apply_of_card_eq (X.convex 𝔭) (mulVec_surjective_map _ hv) eq p).symm

open Label in
theorem _root_.ExactProducts.apply_map_fromRows_empty {O O' : Type} [CommRing O] [CommRing O'] (τ : O →+* O')
    {f : LabelledMatrixFun O' ProfileWithHeight} (hf : IsConvexDegree f) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p) :
    f ((fromRows (0 : Matrix Empty κ O) v).map τ) p = f (v.map τ) p := by
  refine hf.toIsLogVolume.eq_of_ker p (mulVec_surjective_map τ (surjective_fromRows_empty hv))
    (mulVec_surjective_map τ hv) (fun x => ⟨fun h => ?_, fun h => ?_⟩) (by simp)
  · exact funext fun j => congrFun h (Sum.inr j)
  · refine funext fun j => ?_
    rcases j with j | j
    · exact j.elim
    · exact congrFun h j

theorem defect_fromRows_empty (P) {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) (p) :
    X.defect P (fromRows (0 : Matrix Empty κ (𝓞 K)) v) p = X.defect P v p :=
  Finset.sum_congr rfl fun 𝔭 _ => congrArg (_ * ·) (congrArg₂ (· - ·)
    (apply_map_fromRows_empty _ X.thin.toIsConvexDegree hv p)
    (apply_map_fromRows_empty _ (X.convex 𝔭) hv p))

omit [Fintype ρ] [Fintype κ] in
theorem _root_.ExactProducts.bordered_map {O O' : Type} [CommRing O] [CommRing O'] (τ : O →+* O')
    [DecidableEq ρ] (v : Matrix ρ κ O) : v.bordered.map τ = (v.map τ).bordered := by
  simp [fromCols_map]

theorem Good.tame {X : Family K} (good : X.Good) : X.Tame := by
  classical
  refine ⟨Real.log 2, fun P ρ κ _ _ v hv p => le_of_forall_pos_le_add fun ε pos => ?_⟩
  set W := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm with hW
  have W0 : 0 ≤ W := Finset.sum_nonneg fun 𝔭 _ => 𝔭.normalizedLogNorm_pos.le
  have δpos : 0 < ε / (W + 1) := by positivity
  have small : W * (ε / (W + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨H, hH⟩ := ((eventually_all_finset P).2 fun 𝔭 _ =>
    exists_bordered_le (X.convex 𝔭) (fun g a => (X.tailAt 𝔭 g a).trans_eq (one_mul _))
      (v := v.mapAlgebraMap _) (mulVec_surjective_map _ hv) p δpos).exists
  have glob : X.J (v.mapAlgebraMap K) p ≤
      X.J (v.bordered.mapAlgebraMap K) (Sum.elim p fun _ => (0, -H)) := by
    rw [mapAlgebraMap, mapAlgebraMap, bordered_map]
    exact le_bordered X.thin.toIsConvexDegree (mulVec_surjective_map _ hv) p _
  have step : X.defect P v p ≤
      X.defect P v.bordered (Sum.elim p fun _ => (0, -H)) + W * (ε / (W + 1)) := by
    rw [hW, Finset.sum_mul, ← hW, defect, defect, defectOf, defectOf, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun 𝔭 mem => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
    have loc : X.Δ 𝔭 (v.bordered.mapAlgebraMap _) (Sum.elim p fun _ => (0, -H)) ≤
        X.Δ 𝔭 (v.mapAlgebraMap _) p + ε / (W + 1) := by
      rw [mapAlgebraMap, bordered_map]
      exact hH 𝔭 mem
    linarith
  have bound : size v.bordered ≤ size v + Real.log 2 * card κ := sum_log_rowNorm_bordered_le hv
  linarith [good P v (Sum.elim p fun _ => (0, -H))]

end Family

end ExactProducts
