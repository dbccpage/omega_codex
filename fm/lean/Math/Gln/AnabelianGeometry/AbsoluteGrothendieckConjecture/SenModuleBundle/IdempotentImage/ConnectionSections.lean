import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.FixedVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesDecomposition

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Matrix

noncomputable section

section Mem

variable {A : Type*} [CommRing A] {R : ℕ} (Sg : Subring A)

theorem mulVec_mem' {n : ℕ} {M : Matrix (Fin n) (Fin n) A} {v : Fin n → A}
    (hM : ∀ i j, M i j ∈ Sg) (hv : ∀ j, v j ∈ Sg) (i : Fin n) : (M *ᵥ v) i ∈ Sg := by
  simp only [Matrix.mulVec, dotProduct]
  exact Sg.sum_mem fun j _ => Sg.mul_mem (hM i j) (hv j)

theorem identity_matrix_entry_mem (i j : Fin R) : (1 : Matrix (Fin R) (Fin R) A) i j ∈ Sg := by
  rw [Matrix.one_apply]
  split_ifs
  · exact Sg.one_mem
  · exact Sg.zero_mem

theorem reindex_fromBlocks_entry_mem {P Q M N : Matrix (Fin R) (Fin R) A} (hP : ∀ i j, P i j ∈ Sg)
    (hQ : ∀ i j, Q i j ∈ Sg) (hM : ∀ i j, M i j ∈ Sg) (hN : ∀ i j, N i j ∈ Sg) (i j : Fin (R + R)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q M N) i j ∈ Sg := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · exact hP a b
  · exact hQ a b
  · exact hM a b
  · exact hN a b

end Mem

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem isDomain_mvPowerSeries_fin (n : ℕ) : IsDomain (MvPowerSeries (Fin n) Cp) :=
  NoZeroDivisors.to_isDomain _

theorem leafFunctionData_sF_ne_zero {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Y.sF ≠ 0 := by
  intro h
  have h1 := Y.leafDeriv_leafCoord
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem senBlockIdempotent_apply_mem_tateAlgebra {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {R : ℕ}
    {T C : Matrix (Fin R) (Fin R) S.PS} {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius Cp S.g r) (hC : ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (i j : Fin (R + R)) : senBlockIdempotent Y.sF T C i j ∈ tateAlgebraEqualRadius Cp S.g r := by
  refine reindex_fromBlocks_entry_mem _ hT (fun a b => ?_) hC (fun a b => ?_) i j
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (Y.leafCoord_mem r hr) (identity_matrix_entry_mem _ a b)
  · rw [Matrix.sub_apply]
    exact (tateAlgebraEqualRadius Cp S.g r).sub_mem (identity_matrix_entry_mem _ a b) (hT a b)

theorem leafFunctionData_connectionPreservesSections {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : connectionPreservesSections Y := by
  intro R T C C' hmem hI hII r hr w hw
  have := isDomain_mvPowerSeries_fin (Cp := Cp) S.g
  refine ⟨fun i => ?_, (senBlockConnection_fixed_and_firstHalf Y.ds (leafFunctionData_sF_ne_zero Y) Y.leafDeriv_leafCoord hI hII hw.2).1⟩
  have hT := fun i j => (hmem r hr i j).1
  have hC := fun i j => (hmem r hr i j).2.1
  have hC' := fun i j => (hmem r hr i j).2.2
  refine (tateAlgebraEqualRadius Cp S.g r).add_mem (mulVec_mem' _ (senBlockIdempotent_apply_mem_tateAlgebra Y hr hT hC)
    (fun j => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) hr (hw.1 j)) i) (mulVec_mem' _ ?_ hw.1 i)
  refine reindex_fromBlocks_entry_mem _ (fun a b => ?_) hT hC' hC
  rw [Matrix.sub_apply, Matrix.map_apply]
  exact (tateAlgebraEqualRadius Cp S.g r).sub_mem (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) hr (hT a b)) (hC a b)

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
