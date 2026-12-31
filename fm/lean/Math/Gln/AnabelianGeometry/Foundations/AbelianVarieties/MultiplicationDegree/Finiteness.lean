import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.AlgebraicOverRatioField
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.DegreeFinitenessProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField PadicSections.G.SectionRatioAlgebraic IntermediateField

theorem degreeFiniteness_of (hPp : MultiplicationByIntegerProperty) : DegreeFiniteness := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  set F := SectionRatioField K k Ω T (p • X) with hFdef
  obtain ⟨q1, q2, -⟩ := dgQ_of hPp p K k Ω hp hU h T hT X
  have hle : F ≤ PointFieldOverBase K k Ω T X := q2.trans q1
  have hkF : k0 K k Ω ≤ F := le_sup_left
  let A := algebraicClosure F Ω
  have hkA : ∀ c ∈ k0 K k Ω, c ∈ A := by
    intro c hc
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨c, hkF hc⟩ : F)
  have hflpA : ∀ w ∈ T.fl (p • X), w ∈ A := by
    intro w hw
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_ratioField_of_mem_pointField hPp Products₂.ps Products₂.s0a Products₂.c0 hp hU T hT (p • X) w hw
  have htr2 : Algebra.trdeg K (T.fl (p • X)) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L, hL, hleL, halg⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl (p • X)) hC.2 htr2
  have hflX : T.fl X ≤ L := (hPp p K k Ω hp hU h T hT).1 L X hL (le_sup_right.trans hleL)
  have hsA : k0 K k Ω ⊔ T.fl (p • X) ≤ A.restrictScalars K :=
    sup_le (fun c hc => hkA c hc) (fun w hw => hflpA w hw)
  have hflA : ∀ z ∈ T.fl X, IsAlgebraic F z := by
    intro z hz
    have h1 : IsAlgebraic A z :=
      PadicSections.G.ThetaVarieties.isAlgebraic_of_intermediateField_subset (k0 K k Ω ⊔ T.fl (p • X)) A (fun x hx => hsA hx) (halg z (hflX hz))
    exact h1.restrictScalars F
  obtain ⟨t, htf, ht⟩ := fg_def.1 (hT.o5a X)
  have hext : extendScalars hle = adjoin F t := by
    apply le_antisymm
    · intro x hx
      rw [mem_extendScalars] at hx
      have h3 : PointFieldOverBase K k Ω T X ≤ (adjoin F t).restrictScalars K := by
        refine sup_le ?_ ?_
        · intro c hc
          exact (adjoin F t).algebraMap_mem ⟨c, hkF hc⟩
        · rw [← ht, adjoin_le_iff]
          intro z hz
          exact subset_adjoin F t hz
      exact h3 hx
    · rw [adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, mem_extendScalars]
      apply le_sup_right (a := k0 K k Ω)
      rw [← ht]
      exact subset_adjoin K t hz
  have : Finite t := htf.to_subtype
  have hfd : FiniteDimensional F (adjoin F t) := by
    apply finiteDimensional_adjoin
    intro z hz
    apply (hflA z _).isIntegral
    rw [← ht]
    exact subset_adjoin K t hz
  rw [relfinrank_eq_finrank_of_le hle, hext]
  exact Module.finrank_pos.ne'

end PadicSections.G.DegreeFinitenessProof
