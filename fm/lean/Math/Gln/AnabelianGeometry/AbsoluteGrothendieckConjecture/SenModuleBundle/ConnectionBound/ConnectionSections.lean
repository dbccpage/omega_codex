import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.FixedVectors

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.IdempotentImage MvPowerSeries Finset

noncomputable section

open scoped Matrix

section Mat

variable {A : Type*} [CommRing A] {R : ℕ}

theorem reindex_fromBlocks_apply_mem_subring (Sb : Subring A) {P Q M N : Matrix (Fin R) (Fin R) A}
    (hP : ∀ i j, P i j ∈ Sb) (hQ : ∀ i j, Q i j ∈ Sb) (hM : ∀ i j, M i j ∈ Sb)
    (hN : ∀ i j, N i j ∈ Sb) (i j : Fin (R + R)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q M N) i j ∈ Sb := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b
  · exact hP a b
  · exact hQ a b
  · exact hM a b
  · exact hN a b

theorem mulVec_apply_mem_subring (Sb : Subring A) {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    {v : Fin n → A} (hM : ∀ i j, M i j ∈ Sb) (hv : ∀ j, v j ∈ Sb) (i : Fin n) :
    (M *ᵥ v) i ∈ Sb := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ => mul_mem (hM i j) (hv j)

theorem one_matrix_apply_mem_subring (Sb : Subring A) (i j : Fin R) : (1 : Matrix (Fin R) (Fin R) A) i j ∈ Sb := by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

end Mat

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Leaf

variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

theorem sF_ne_zero : Y.sF ≠ 0 := by
  intro h
  have h1 := Y.leafDeriv_leafCoord
  rw [h, map_zero] at h1
  exact zero_ne_one h1

variable {R : ℕ} (T C C' : Matrix (Fin R) (Fin R) S.PS)

theorem senBlockIdempotent_entry_mem_tateAlgebra {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hC : ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r) (i j : Fin (R + R)) :
    senBlockIdempotent Y.sF T C i j ∈ tateAlgebraEqualRadius Cp S.g r := by
  refine reindex_fromBlocks_apply_mem_subring _ hT (fun a b => ?_) hC (fun a b => ?_) i j
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_mem (Y.leafCoord_mem r hr) (one_matrix_apply_mem_subring _ a b)
  · rw [Matrix.sub_apply]
    exact sub_mem (one_matrix_apply_mem_subring _ a b) (hT a b)

theorem senConnectionMatrix_mem_tateAlgebra {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hC : ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r) (hC' : ∀ i j, C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (i j : Fin (R + R)) : senConnectionMatrix (⇑Y.ds) T C C' i j ∈ tateAlgebraEqualRadius Cp S.g r := by
  refine reindex_fromBlocks_apply_mem_subring _ (fun a b => ?_) hT hC' hC i j
  rw [Matrix.sub_apply, Matrix.map_apply]
  exact sub_mem (gaussNorm_ds_le Y hr (hT a b)).1 (hC a b)

theorem senBlockConnection_mem_tateAlgebra {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hC : ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r) (hC' : ∀ i j, C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    {w : Fin (R + R) → S.PS} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) (i : Fin (R + R)) :
    senBlockConnection (⇑Y.ds) Y.sF T C C' w i ∈ tateAlgebraEqualRadius Cp S.g r := by
  unfold senBlockConnection
  rw [Pi.add_apply]
  exact add_mem (mulVec_apply_mem_subring _ (senBlockIdempotent_entry_mem_tateAlgebra Y T C hr hT hC) (fun j => (gaussNorm_ds_le Y hr (hw j)).1) i)
    (mulVec_apply_mem_subring _ (senConnectionMatrix_mem_tateAlgebra Y T C C' hr hT hC hC') hw i)

theorem connectionPreservesSections_holds : connectionPreservesSections Y := by
  intro R T C C' hmem hI hII r hr w hw
  refine ⟨senBlockConnection_mem_tateAlgebra Y T C C' hr (fun i j => (hmem r hr i j).1) (fun i j => (hmem r hr i j).2.1)
    (fun i j => (hmem r hr i j).2.2) hw.1, ?_⟩
  exact (senBlockConnection_fixed_and_firstHalf Y.ds (sF_ne_zero Y) Y.leafDeriv_leafCoord hI hII hw.2).1

theorem senBlockConnection_add (u v : Fin (R + R) → S.PS) :
    senBlockConnection (⇑Y.ds) Y.sF T C C' (u + v) =
      senBlockConnection (⇑Y.ds) Y.sF T C C' u + senBlockConnection (⇑Y.ds) Y.sF T C C' v := by
  unfold senBlockConnection
  have h : (fun i => Y.ds ((u + v) i)) = (fun i => Y.ds (u i)) + (fun i => Y.ds (v i)) :=
    funext fun i => map_add Y.ds (u i) (v i)
  rw [h, Matrix.mulVec_add, Matrix.mulVec_add]
  abel

theorem senBlockConnection_zero : senBlockConnection (⇑Y.ds) Y.sF T C C' 0 = 0 := by
  have h := senBlockConnection_add Y T C C' 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

theorem senBlockConnection_iterate_add (k : ℕ) (u v : Fin (R + R) → S.PS) :
    (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] (u + v) =
      (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] u + (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [senBlockConnection_add, ih]

theorem senBlockConnection_iterate_zero (k : ℕ) : (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] 0 = 0 :=
  Function.iterate_fixed (senBlockConnection_zero Y T C C') k

theorem senBlockConnection_iterate_sum (k : ℕ) {ι : Type*} (s : Finset ι) (g : ι → Fin (R + R) → S.PS) :
    (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] (∑ j ∈ s, g j) =
      ∑ j ∈ s, (senBlockConnection (⇑Y.ds) Y.sF T C C')^[k] (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact senBlockConnection_iterate_zero Y T C C' k
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, senBlockConnection_iterate_add, ih]

theorem senBlockConnection_leibniz (f : S.PS) {v : Fin (R + R) → S.PS} (hv : (senBlockIdempotent Y.sF T C) *ᵥ v = v) :
    senBlockConnection (⇑Y.ds) Y.sF T C C' (f • v) =
      Y.ds f • v + f • senBlockConnection (⇑Y.ds) Y.sF T C C' v := by
  unfold senBlockConnection
  have h1 : (fun i => Y.ds ((f • v) i)) = f • (fun i => Y.ds (v i)) + Y.ds f • v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
    ring
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, Matrix.mulVec_smul,
    smul_add]
  abel

end Leaf

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
