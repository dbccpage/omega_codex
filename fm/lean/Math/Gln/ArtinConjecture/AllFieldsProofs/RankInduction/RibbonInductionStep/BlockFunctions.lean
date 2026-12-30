import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonErrorCalculus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem triangular_sup_offDiag_le_maximalIdeal (hb : blks O D ≤ maximalIdeal (𝔹 O D)) :
    ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} ≤ maximalIdeal (𝔹 O D) := by
  refine sup_le (sup_le hb (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
  · rintro r (rfl | ⟨v, g, i, k, ⟨h, rfl⟩ | rfl⟩)
    · simpa [uB, Blk.of] using Ser.X_mem (O := O) (BlockCoordinate.w : BlockCoordinate D)
    · have hik : i ≠ k := by
        unfold Out at h
        split_ifs at h
        · exact (Fin.ne_of_lt h).symm
        · exact Fin.ne_of_lt h
      simpa [uB, Blk.of, Matrix.one_apply_ne hik] using Ser.X_mem (O := O) (BlockCoordinate.c v g i k)
    · simpa [uB, Blk.of] using sub_mem (Ser.X_mem (O := O) (BlockCoordinate.c v g i i)) (Ser.X_mem (O := O) (BlockCoordinate.δ v g i))
  · rintro r ⟨v, g, i, k, hik, rfl⟩
    simpa [uB, Blk.of, Matrix.one_apply_ne hik] using Ser.X_mem (O := O) (BlockCoordinate.c v g i k)

theorem blockFunction_mem_ordinary_of_le_maximalIdeal (hb : blks O D ≤ maximalIdeal (𝔹 O D)) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : (uB O D).f v g ∈ ordinaryBlockComponent O D := by
  have h1 : (1 : 𝔹 O D) ∉ ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} := fun h =>
    (maximalIdeal.isMaximal (𝔹 O D)).ne_top ((Ideal.eq_top_iff_one _).2 (triangular_sup_offDiag_le_maximalIdeal hb h))
  have hf : (uB O D).f v g ∈ ordinaryBlockIdeal O D := by
    unfold Blk.f Matrix.trace
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact le_sup_right (a := blks O D) (Ideal.subset_span (Or.inr ⟨v, g, i, i, Or.inr rfl⟩))
  exact Ideal.subset_span ⟨1, h1, by simpa using hf⟩

end ArtinAllFieldsProofs.RibbonErrorCalculus
