import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.IndependentValues

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem trdeg_adjoin_le_trdeg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L E : IntermediateField K Ω) :
    Algebra.trdeg L (IntermediateField.adjoin L (E : Set Ω)) ≤ Algebra.trdeg K E := by
  obtain ⟨s, hs, -, has⟩ := PadicSections.G.TranscendenceDegreeSupBound.basis_set E
  have hle : IntermediateField.adjoin L (E : Set Ω) ≤
      (algebraicClosure (IntermediateField.adjoin L s) Ω).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine isAlgebraic_of_intermediateField_subset (IntermediateField.adjoin K s) (IntermediateField.adjoin L s)
      (fun x hx => ?_) (has y hy)
    have h1 : IntermediateField.adjoin K s ≤ (IntermediateField.adjoin L s).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin L s hz
    exact h1 hx
  calc Algebra.trdeg L (IntermediateField.adjoin L (E : Set Ω))
      ≤ Algebra.trdeg L ((algebraicClosure (IntermediateField.adjoin L s) Ω).restrictScalars L) :=
        PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hle
    _ = Algebra.trdeg L (IntermediateField.adjoin L s) := PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq _
    _ ≤ Cardinal.mk s := PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le s
    _ ≤ Algebra.trdeg K E := hs

theorem isAlgClosedFiniteTrdeg_algebraicClosure {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (F : IntermediateField K Ω) (hF : Algebra.trdeg K F < Cardinal.aleph0) :
    IsAlgClosedFiniteTrdeg ((algebraicClosure F Ω).restrictScalars K) := by
  refine ⟨?_, by rw [PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq]; exact hF⟩
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  exact IsAlgClosed.of_ringEquiv (k := algebraicClosure F Ω) _
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

theorem exists_eq_of_tupleDivisor_pos {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (P : Fin C.g → C.CurvePlace₂) (W : C.CurvePlace₂) (h : 0 < C.PlaceSumDivisor₂ P W) : ∃ i, P i = W := by
  by_contra hn
  push Not at hn
  have h0 : C.PlaceSumDivisor₂ P W = 0 := by
    unfold Cv.PlaceSumDivisor₂
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (hn j)]
  rw [h0] at h
  exact lt_irrefl _ h

theorem one_le_tupleDivisor_apply {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (P : Fin C.g → C.CurvePlace₂) (j : Fin C.g) : 1 ≤ C.PlaceSumDivisor₂ P (P j) := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  calc (1 : ℤ) = Finsupp.single (P j) 1 (P j) := by simp
    _ ≤ ∑ i, Finsupp.single (P i) (1 : ℤ) (P j) :=
      Finset.single_le_sum (f := fun i => Finsupp.single (P i) (1 : ℤ) (P j))
        (fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> omega) (Finset.mem_univ j)

end PadicSections.G.ThetaVarieties
