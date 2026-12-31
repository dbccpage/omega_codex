import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Homogeneity
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.HadamardBound
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Parts

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {X : Family K}

theorem homogeneous_of_nsmul {O : Type} [CommRing O] {f : LabelledMatrixFun O ProfileWithHeight}
    (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (h : ∀ (n : ℕ) p, f v (((n + 1 : ℕ) : ℝ≥0) • p) = (n + 1) * f v p) (c : ℝ≥0) (hc : 0 < c) (p) :
    f v (c • p) = c * f v p := by
  have ge (c : ℝ≥0) (hc : 0 < c) (p) : c * f v p ≤ f v (c • p) := by
    obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
    have one : 1 ≤ ((n + 1 : ℕ) : ℝ≥0) * c := by
      rw [← div_le_iff₀ hc, one_div]
      exact hn.le.trans (by simp)
    have le := mul_le_apply_smul hf hv one p
    rw [mul_smul, h] at le
    push_cast at le
    rw [mul_assoc] at le
    exact le_of_mul_le_mul_left le (by positivity)
  refine le_antisymm ?_ (ge c hc p)
  have le := ge c⁻¹ (inv_pos.2 hc) (c • p)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, NNReal.coe_inv,
    inv_mul_le_iff₀ (NNReal.coe_pos.2 hc)] at le
  exact le

variable (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι)

theorem Family.Tame.mass_rayAt_eq (tame : X.Tame) (𝔭) (s : Bool) :
    mass (X.rayAt 𝔭 w) s = mass (X.ray w) s := by
  simp only [mass, tame.dim_rayAt w 𝔭]

theorem Family.piece_homogeneous (X : Family K) (s : Bool) (pos : 0 < mass (X.ray w) s)
    {v : Matrix ρ κ K} (hv : v.mulVec.Surjective) (c : ℝ≥0) (hc : 0 < c) (p) :
    piece X.thin.toIsConvexDegree (X.ray w) s v (c • p) =
      c * piece X.thin.toIsConvexDegree (X.ray w) s v p := by
  have eq := homogeneous_of_nsmul (isConvexDegree_part _ (X.ray w) X.tail s pos) hv
    (fun n p => by simp only [part, X.piece_nsmul w s hv, mul_div_assoc]) c hc p
  simp only [part, ← mul_div_assoc] at eq
  exact (div_left_inj' pos.ne').1 eq

theorem Family.Tame.piece_le (tame : X.Tame) (s : Bool) (pos : 0 < mass (X.ray w) s) (𝔭)
    {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) (p) :
    piece (X.convex 𝔭) (X.rayAt 𝔭 w) s (v.mapAlgebraMap _) p ≤
      piece X.thin.toIsConvexDegree (X.ray w) s (v.mapAlgebraMap K) p := by
  have same := tame.mass_rayAt_eq w 𝔭 s
  obtain ⟨C, hC⟩ := tame.piece_le_add w s 𝔭 hv
  have le := le_of_le_add_const
    (isConvexDegree_part _ (X.rayAt 𝔭 w) (X.tailAt 𝔭) s (same ▸ pos))
    (Matrix.mulVec_surjective_map (algebraMap _ _) hv)
    (J := fun p => piece X.thin.toIsConvexDegree (X.ray w) s (v.mapAlgebraMap K) p /
      mass (X.ray w) s)
    (fun c hc p => by
      rw [X.piece_homogeneous w s pos (Matrix.mulVec_surjective_map _ hv) c hc, mul_div_assoc])
    (C := C / mass (X.ray w) s) (fun p => by
      rw [part, same, ← add_div]
      exact div_le_div_of_nonneg_right (hC p) pos.le) p
  rw [part, same] at le
  exact (div_le_div_iff_of_pos_right pos).1 le

theorem Family.Tame.defect_piece_le (tame : X.Tame) (s : Bool) (pos : 0 < mass (X.ray w) s) :
    ∃ C : ℝ, ∀ P {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
      v.mulVec.Surjective → ∀ p,
        defectOf (piece X.thin.toIsConvexDegree (X.ray w) s)
          (fun 𝔭 => piece (X.convex 𝔭) (X.rayAt 𝔭 w) s) P v p ≤
            mass (X.ray w) s * size v + C * card κ := by
  classical
  obtain ⟨C, hC⟩ := tame.defect_piece_le_of_subset w s
  refine ⟨C, fun P ρ κ _ _ v hv p => .trans ?_ (hC (P ∪ Finset.univ.biUnion fun j =>
    primeSupport ((⌈v.rowNorm j⌉₊ : ℕ) : 𝓞 K)) hv (fun j => (Finset.subset_biUnion_of_mem
      (fun j => primeSupport ((⌈v.rowNorm j⌉₊ : ℕ) : 𝓞 K)) (Finset.mem_univ j)).trans
        Finset.subset_union_right) p)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (tame.piece_le w s pos 𝔭 hv p))

end ExactProducts
