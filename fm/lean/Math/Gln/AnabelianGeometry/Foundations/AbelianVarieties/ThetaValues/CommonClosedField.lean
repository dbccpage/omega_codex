import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.ClosedExtension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CommonClosedField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem fixedOver_mono (T : ThetaVarietyData K Ω) {L L' : IntermediateField K Ω} (h : L ≤ L') {X : T.M} (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L' X := fun σ hσ => hX σ fun c hc => hσ c (h hc)

theorem cl_join (hΩ : IsAlgClosed Ω) {L L' : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L') :
    ∃ L'' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L'' ∧ L ≤ L'' ∧ L' ≤ L'' := by
  have := hΩ
  let L1 : IntermediateField K Ω := (algebraicClosure ↥(L ⊔ L') Ω).restrictScalars K
  have h1 : L ⊔ L' ≤ L1 := fun x hx => by
    show x ∈ algebraicClosure ↥(L ⊔ L') Ω
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : ↥(L ⊔ L'))
  refine ⟨L1, ⟨?_, ?_⟩, le_sup_left.trans h1, le_sup_right.trans h1⟩
  · show IsAlgClosed (algebraicClosure ↥(L ⊔ L') Ω)
    exact (IsAlgClosed.algebraicClosure_eq_bot_iff (F := ↥(algebraicClosure ↥(L ⊔ L') Ω)) (E := Ω)).mp
      (algebraicClosure.algebraicClosure_eq_bot (F := ↥(L ⊔ L')) (E := Ω))
  · refine (PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq (L ⊔ L')).trans_lt ?_
    exact lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le L L') (Cardinal.add_lt_aleph0 hL.2 hL'.2)

theorem cl_fix (hΩ : IsAlgClosed Ω) (T : ThetaVarietyData K Ω) (h : ∀ X : T.M, ∃ L, IsAlgClosedFiniteTrdeg L ∧ T.IsFixedOverSubfield L X) (s : Finset T.M) :
    ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ ∀ X ∈ s, T.IsFixedOverSubfield L X := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL, -⟩ := h 0
    exact ⟨L, hL, fun X hX => absurd hX (Finset.notMem_empty X)⟩
  | insert x s _ ih =>
    obtain ⟨L, hL, hs⟩ := ih
    obtain ⟨L', hL', hx⟩ := h x
    obtain ⟨L'', hL'', h1, h2⟩ := cl_join hΩ hL hL'
    refine ⟨L'', hL'', fun X hX => ?_⟩
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact fixedOver_mono T h2 hx
    · exact fixedOver_mono T h1 (hs X hX)

end CommonClosedField

end PadicSections.G.Mv
