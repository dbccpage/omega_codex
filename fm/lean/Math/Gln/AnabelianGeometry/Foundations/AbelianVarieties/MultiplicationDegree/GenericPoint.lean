import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.RatioField
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum

noncomputable section

open Classical

namespace PadicSections.G.DegreeGenericProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField IntermediateField

theorem degreeGenericPoint_of (hPp : MultiplicationByIntegerProperty) : DegreeGenericPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have htr1 : Algebra.trdeg K (k0 K k Ω) < Cardinal.aleph0 := hC.2
  have htr2 : Algebra.trdeg K (T.fl (p • X)) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L, hL, hle, halg⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl (p • X)) htr1 htr2
  have hflX : T.fl X ≤ L := (hPp p K k Ω hp hU h T hT).1 L X hL (le_sup_right.trans hle)
  have hsub : adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω) ≤ adjoin (k0 K k Ω) (T.fl X : Set Ω) :=
    adjoin.mono _ _ _ (pointField_nsmul_le T hT X p)
  have hincl : ∀ x ∈ k0 K k Ω ⊔ T.fl (p • X), x ∈ adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω) := by
    intro x hx
    have h2 : k0 K k Ω ⊔ T.fl (p • X) ≤
        (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)).restrictScalars K := by
      refine sup_le ?_ ?_
      · intro c hc
        exact (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)).algebraMap_mem ⟨c, hc⟩
      · intro c hc
        exact subset_adjoin (k0 K k Ω) _ hc
    exact h2 hx
  unfold ThetaVarietyData.Gen at hX ⊢
  apply le_antisymm
  · rw [← hX]
    apply trdeg_le_of_forall_isAlgebraic
    intro x hx
    exact isAlgebraic_algebraMap (⟨x, hsub hx⟩ : adjoin (k0 K k Ω) (T.fl X : Set Ω))
  · rw [← hX]
    apply trdeg_le_of_forall_isAlgebraic
    intro x hx
    have hS : adjoin (k0 K k Ω) (T.fl X : Set Ω) ≤
        (algebraicClosure (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)) Ω).restrictScalars (k0 K k Ω) := by
      rw [adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_of_intermediateField_subset (k0 K k Ω ⊔ T.fl (p • X)) (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω))
        hincl (halg z (hflX hz))
    have := hS hx
    rw [mem_restrictScalars, mem_algebraicClosure_iff] at this
    exact this

end PadicSections.G.DegreeGenericProof
