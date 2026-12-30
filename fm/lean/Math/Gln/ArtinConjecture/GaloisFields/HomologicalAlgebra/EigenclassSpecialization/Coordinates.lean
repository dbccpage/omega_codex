import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CommutingStableLattice

variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {J : Type} (b : Module.Basis J Ω L)

def basisCoordinateVector {m : ℕ} (j : J) (v : Fin m → L) : Fin m → Ω := fun i => b.repr (v i) j

theorem coordinate_mulVec {m m' : ℕ} (P : Matrix (Fin m') (Fin m) Ω) (v : Fin m → L) (j : J) :
    basisCoordinateVector b j (P.map (algebraMap Ω L) *ᵥ v) = P *ᵥ basisCoordinateVector b j v := by
  funext i
  simp only [basisCoordinateVector, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have : ∀ l, algebraMap Ω L (P i l) * v l = P i l • v l := fun l => (Algebra.smul_def _ _).symm
  simp_rw [this, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem coordinate_sub {m : ℕ} (v w : Fin m → L) (j : J) : basisCoordinateVector b j (v - w) = basisCoordinateVector b j v - basisCoordinateVector b j w := by
  funext i; simp [basisCoordinateVector]

theorem coordinate_smul {m : ℕ} (c : Ω) (v : Fin m → L) (j : J) :
    basisCoordinateVector b j (algebraMap Ω L c • v) = c • basisCoordinateVector b j v := by
  funext i
  simp only [basisCoordinateVector, Pi.smul_apply, smul_eq_mul]
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem coordinate_zero {m : ℕ} (j : J) : basisCoordinateVector b j (0 : Fin m → L) = 0 := by
  funext i; simp [basisCoordinateVector]

theorem mem_range_map_of_crd_mem_range {m r : ℕ} (D : Matrix (Fin m) (Fin r) Ω) (v : Fin m → L)
    (h : ∀ j, basisCoordinateVector b j v ∈ LinearMap.range D.mulVecLin) :
    v ∈ LinearMap.range (D.map (algebraMap Ω L)).mulVecLin := by
  classical
  set s : Finset J := Finset.univ.biUnion fun i => (b.repr (v i)).support
  have hv : v = ∑ j ∈ s, b j • (fun i => algebraMap Ω L (basisCoordinateVector b j v i)) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisCoordinateVector]
    conv_lhs => rw [← b.linearCombination_repr (v i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (show (b.repr (v i)).support ⊆ s from
      fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · intro j _; exact zero_smul _ _
  rw [hv]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨w, hw⟩ := h j
  refine ⟨fun i => algebraMap Ω L (w i), ?_⟩
  funext i
  simp only [Matrix.mulVecLin_apply] at hw ⊢
  rw [← hw, RingHom.map_mulVec]
  rfl

theorem crd_mem_range_of_mem_range_map {m r : ℕ} (D : Matrix (Fin m) (Fin r) Ω) (v : Fin m → L)
    (h : v ∈ LinearMap.range (D.map (algebraMap Ω L)).mulVecLin) (j : J) :
    basisCoordinateVector b j v ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨basisCoordinateVector b j w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, coordinate_mulVec]⟩

end ArtinGaloisProofs.CommutingStableLattice
