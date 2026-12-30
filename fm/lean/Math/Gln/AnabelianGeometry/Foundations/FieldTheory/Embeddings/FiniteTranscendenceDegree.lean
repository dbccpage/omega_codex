import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.FiniteOrbitAlgebraic
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main02

noncomputable section

open Classical

namespace PadicSections.G.TranscendenceDegreeRange

open PadicSections.B PadicSections.G.ThetaVarieties

theorem eqOn_adjoin {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (σ σ' : Ω →+* Ω)
    (hF : ∀ c : F, σ (algebraMap F Ω c) = σ' (algebraMap F Ω c)) (S : Set Ω)
    (hS : ∀ x ∈ S, σ x = σ' x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = σ' x := by
  intro x hx
  have hle : (IntermediateField.adjoin F S).toSubfield ≤ RingHom.eqLocusField σ σ' := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro y (⟨c, rfl⟩ | hy)
    · exact hF c
    · exact hS y hy
  exact hle hx

theorem trdeg_range {K k E Ω : Type} [Field K] [Field k] [Field E] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [Algebra k E]
    (hk : Algebra.IsAlgebraic K k) (hE : (⊤ : IntermediateField k E).FG) (ι : E →ₐ[k] Ω) :
    Algebra.trdeg K (ι.fieldRange.restrictScalars K) < Cardinal.aleph0 := by
  obtain ⟨s, hs⟩ := PadicSections.G.FiniteOrbitAlgebraic.fg_range ι hE
  set F1 : IntermediateField K Ω := IntermediateField.adjoin K (s : Set Ω)
  have h1 : Algebra.trdeg K F1 < Cardinal.aleph0 := by
    refine lt_of_le_of_lt (PadicSections.G.ThetaVarieties.AdjoinTranscendenceDegreeBound.trdeg_adjoin_le (K := K) (s : Set Ω)) ?_
    exact Cardinal.lt_aleph0_of_finite _
  refine lt_of_le_of_lt (PadicSections.G.ThetaVarieties.AdjoinTranscendenceDegreeBound.trdeg_le_of_alg F1 _ ?_) h1
  intro a ha
  have ha' : a ∈ IntermediateField.adjoin k (s : Set Ω) := by
    rw [hs, show Set.range ι = (ι.fieldRange : Set Ω) from (AlgHom.coe_fieldRange ι).symm,
      IntermediateField.adjoin_self]
    exact ha
  have hle : (IntermediateField.adjoin k (s : Set Ω)).toSubfield ≤
      (algebraicClosure F1 Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro y (⟨c, rfl⟩ | hy)
    · have hc : IsAlgebraic K (algebraMap k Ω c) := by
        have := (hk.isAlgebraic c).algHom (IsScalarTower.toAlgHom K k Ω)
        simpa using this
      exact mem_algebraicClosure_iff.2 (hc.extendScalars (algebraMap K F1).injective)
    · have hyF : y ∈ F1 := IntermediateField.subset_adjoin K _ hy
      exact mem_algebraicClosure_iff.2
        ((isAlgebraic_algebraMap (R := F1) (⟨y, hyF⟩ : F1)))
  exact mem_algebraicClosure_iff.1 (hle ha')

end PadicSections.G.TranscendenceDegreeRange
