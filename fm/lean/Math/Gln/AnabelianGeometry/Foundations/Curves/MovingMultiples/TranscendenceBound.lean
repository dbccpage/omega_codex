import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum

noncomputable section

open Classical IntermediateField Cardinal

namespace PadicSections.G.ThetaVarieties

theorem trdeg_le_of_forall_isAlgebraic {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (E₁ E₂ : IntermediateField L Ω)
    (h : ∀ x ∈ E₁, IsAlgebraic E₂ x) : Algebra.trdeg L E₁ ≤ Algebra.trdeg L E₂ := by
  have hle : E₁ ≤ (algebraicClosure E₂ Ω).restrictScalars L := fun x hx => by
    rw [mem_restrictScalars, mem_algebraicClosure_iff]; exact h x hx
  exact (PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hle).trans (PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq E₂).le

theorem trdeg_adjoin_le_of_trdeg_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L E : IntermediateField K Ω)
    (n : ℕ) (hE : Algebra.trdeg K E ≤ n) :
    Algebra.trdeg L (IntermediateField.adjoin L (E : Set Ω)) ≤ n := by
  obtain ⟨s, hs, -, has⟩ := PadicSections.G.TranscendenceDegreeSupBound.basis_set E
  have hKL : ∀ x ∈ IntermediateField.adjoin K s, x ∈ IntermediateField.adjoin L s := by
    intro x hx
    have h2 : IntermediateField.adjoin K s ≤ (IntermediateField.adjoin L s).restrictScalars K :=
      IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin L s hz
    exact h2 hx
  refine le_trans ?_ (le_trans hs hE)
  refine le_trans (trdeg_le_of_forall_isAlgebraic _ (IntermediateField.adjoin L s) ?_)
    (PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le s)
  intro y hy
  have hle : IntermediateField.adjoin L (E : Set Ω) ≤
      (algebraicClosure (IntermediateField.adjoin L s) Ω).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_of_intermediateField_subset (IntermediateField.adjoin K s) (IntermediateField.adjoin L s) hKL (has z hz)
  have := hle hy
  rw [mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

end PadicSections.G.ThetaVarieties
