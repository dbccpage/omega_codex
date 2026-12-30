import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section D
variable {K : Type} [NormedCommRing K] (C : Ce K)

theorem isClosed_subring_A₂ : IsClosed (C.A : Set K) := by
  have hc : Continuous C.a := AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by
    rw [one_mul]; exact (C.sp x).2.1)
  have : (C.A : Set K) = {x | C.a x = x} := by
    ext x; exact (C.sp x).2.2.2.1
  rw [this]
  exact isClosed_eq hc continuous_id

theorem exists_inv_mem_A_of_norm_sub_one_lt {u : K} (hu : u ∈ C.A) (h1 : ‖u - 1‖ < 1) : ∃ v ∈ C.A, u * v = 1 := by
  haveI : CompleteSpace K := C.um.2.1
  haveI : CompleteSpace C.A := (isClosed_subring_A₂ C).completeSpace_coe
  let t : C.A := ⟨1 - u, sub_mem (one_mem _) hu⟩
  have ht : ‖t‖ < 1 := by
    show ‖(1 : K) - u‖ < 1
    rw [norm_sub_rev]; exact h1
  let U := Units.oneSub t ht
  refine ⟨((U⁻¹ : (C.A)ˣ) : C.A), (((U⁻¹ : (C.A)ˣ) : C.A)).2, ?_⟩
  have hU : ((U : C.A) : K) = u := by
    simp [U, Units.val_oneSub, t]
  rw [← hU, ← Subring.coe_mul, Units.mul_inv]
  rfl

def UnitBallSubring₅ : Subring C.A where
  carrier := {x | ‖((x : C.A) : K)‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, Subring.coe_mul] at *
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg ((x : C.A) : K), norm_nonneg ((y : C.A) : K)])
  one_mem' := by
    simp only [Set.mem_setOf_eq, Subring.coe_one]
    exact C.um.2.2.1
  add_mem' := by
    intro x y hx hy
    haveI := C.um.1
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq, Subring.coe_neg, norm_neg] at *
    exact hx

def OpenUnitBallIdeal₄ : Ideal (UnitBallSubring₅ C) where
  carrier := {x | ‖(((x : C.A) : C.A) : K)‖ < 1}
  add_mem' := by
    intro x y hx hy
    haveI := C.um.1
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul] at *
    have hc : ‖((c : C.A) : K)‖ ≤ 1 := c.2
    calc ‖((c : C.A) : K) * ((x : C.A) : K)‖ ≤ ‖((c : C.A) : K)‖ * ‖((x : C.A) : K)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖((x : C.A) : K)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem exists_left_inv_one_add_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ C.A ∧ ‖M i j‖ < 1) :
    ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ C.A) ∧ N * (1 + M) = 1 := by
  let M' : Matrix (Fin n) (Fin n) (UnitBallSubring₅ C) := fun i j => ⟨⟨M i j, (hM i j).1⟩, le_of_lt (hM i j).2⟩
  let φ : UnitBallSubring₅ C →+* K := C.A.subtype.comp (UnitBallSubring₅ C).subtype
  have hφA : ∀ x, φ x ∈ C.A := fun x => (x : C.A).2
  have hX : φ.mapMatrix (1 + M') = 1 + M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply]
    split_ifs <;> simp [φ, M']
  have hd : Matrix.det (1 + M') - 1 ∈ OpenUnitBallIdeal₄ C := by
    rw [← Ideal.Quotient.eq, map_one, RingHom.map_det]
    have : (Ideal.Quotient.mk (OpenUnitBallIdeal₄ C)).mapMatrix (1 + M') = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply]
      have h0 : Ideal.Quotient.mk (OpenUnitBallIdeal₄ C) (M' i j) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (hM i j).2
      rw [h0, add_zero]
      split_ifs <;> simp
    rw [this, Matrix.det_one]
  have hu : Matrix.det (1 + M) = φ (Matrix.det (1 + M')) := by rw [RingHom.map_det, hX]
  have hu1 : ‖Matrix.det (1 + M) - 1‖ < 1 := by
    rw [hu, ← map_one φ, ← map_sub]
    exact hd
  obtain ⟨v, hvA, hv⟩ := exists_inv_mem_A_of_norm_sub_one_lt C (by rw [hu]; exact hφA _) hu1
  have hadj : (1 + M).adjugate = φ.mapMatrix (1 + M').adjugate := by rw [RingHom.map_adjugate, hX]
  refine ⟨v • (1 + M).adjugate, fun i j => ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, hadj]
    exact mul_mem hvA (hφA _)
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hv, one_smul]

theorem span_one_add_matrix_eq_span {n : ℕ} (e : Fin n → K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, M i j ∈ C.A ∧ ‖M i j‖ < 1) :
    Submodule.span C.A (Set.range fun i => e i + ∑ j, M i j * e j) = Submodule.span C.A (Set.range e) := by
  have hX : ∀ i j, (1 + M) i j ∈ C.A := by
    intro i j
    rw [Matrix.add_apply, Matrix.one_apply]
    split_ifs
    · exact add_mem (one_mem _) (hM i j).1
    · exact add_mem (zero_mem _) (hM i j).1
  have hf : ∀ i, e i + ∑ j, M i j * e j = ∑ j, (1 + M) i j * e j := by
    intro i
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
  obtain ⟨N, hNA, hN⟩ := exists_left_inv_one_add_matrix C M hM
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, hf i]
    refine Submodule.sum_mem _ fun j _ => ?_
    have := Submodule.smul_mem (Submodule.span C.A (Set.range e)) (⟨(1 + M) i j, hX i j⟩ : C.A)
      (Submodule.subset_span (⟨j, rfl⟩ : e j ∈ Set.range e))
    exact this
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have he : e i = ∑ j, N i j * (∑ k, (1 + M) j k * e k) := by
      calc e i = ∑ k, (N * (1 + M)) i k * e k := by rw [hN]; simp [Matrix.one_apply]
        _ = ∑ j, N i j * (∑ k, (1 + M) j k * e k) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    rw [SetLike.mem_coe, he]
    refine Submodule.sum_mem _ fun j _ => ?_
    have := Submodule.smul_mem (Submodule.span C.A (Set.range fun i => e i + ∑ j, M i j * e j)) (⟨N i j, hNA i j⟩ : C.A)
      (Submodule.subset_span (⟨j, hf j⟩ : (∑ k, (1 + M) j k * e k) ∈ Set.range fun i => e i + ∑ j, M i j * e j))
    exact this
end D

end PadicSections.G.LocalCurveModels
