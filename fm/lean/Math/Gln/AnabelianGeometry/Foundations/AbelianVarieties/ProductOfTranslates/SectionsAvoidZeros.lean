import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.AvoidingZeros
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FirstSliceRegular
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.GenericPointNeg

open PadicSections.G.ThetaVarieties PadicSections.G.AvoidingZeros

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem cl_over (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (F : Finset T.M) : ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ L ≤ L' ∧ ∀ x ∈ F, T.IsFixedOverSubfield L' x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L, hL, le_rfl, by simp⟩
  | insert x F _ ih =>
    obtain ⟨L1, hL1, hLL1, hF⟩ := ih
    obtain ⟨Lx, hLx, hx⟩ := hT.o5h x
    obtain ⟨L2, hL2, hle, -⟩ := (c0_of p K k Ω hp hU).2.2.1 L1 Lx hL1.2 hLx.2
    refine ⟨L2, hL2, hLL1.trans (le_sup_left.trans hle), ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ThetaProductFreezeSecond.isRationalPoint_of_le T (le_sup_right.trans hle) hx
    · exact ThetaProductFreezeSecond.isRationalPoint_of_le T (le_sup_left.trans hle) (hF y hy)

theorem gen_neg (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} {Z : T.M} (hZ : T.Gen h L Z) :
    T.Gen h L (-Z) := by
  have e : IntermediateField.adjoin L (T.fl (-Z) : Set Ω) = IntermediateField.adjoin L (T.fl Z : Set Ω) := by
    apply le_antisymm
    · exact IntermediateField.adjoin.mono L _ _ (fun a ha => PointFieldGenericSum.pointField_neg_le₂ hT Z ha)
    · have h1 := PointFieldGenericSum.pointField_neg_le₂ hT (-Z)
      rw [neg_neg] at h1
      exact IntermediateField.adjoin.mono L _ _ (fun a ha => h1 ha)
  unfold ThetaVarietyData.Gen at *
  rw [e]; exact hZ

theorem section_avoids_zeros (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω} (hn : 2 ≤ n)
    (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L n A) (hf0 : f ≠ 0) : TranslatesAvoidZeros f := by
  intro F
  obtain ⟨L', hL', hLL', hF⟩ := cl_over hp hU hT L hL F
  obtain ⟨Z, hZ⟩ := hT.o6c L' hL'
  have hf' : f ∈ T.Sec L' n A := (hS0b p K k Ω hp hU h T hT L hL n A f hn hA hf).2.1 L' hL' hLL'
  have hA' : T.IsFixedOverSubfield L' A := ThetaProductFreezeSecond.isRationalPoint_of_le T hLL' hA
  have key := (hS0b p K k Ω hp hU h T hT L' hL' n A f hn hA' hf').1 hf0
  refine ⟨Z, fun x hx => ⟨key _ ?_, key _ ?_⟩⟩
  · exact PointFieldGenericSum.gen_add hT (ThetaProductFreezeSecond.fl_le_of_fx_of_Cl hp hU T hT L' hL' x (hF x hx)) hZ
  · rw [sub_eq_neg_add]
    exact PointFieldGenericSum.gen_add hT (ThetaProductFreezeSecond.fl_le_of_fx_of_Cl hp hU T hT L' hL' x (hF x hx)) (gen_neg hT hZ)

end PadicSections.G.GenericPointNeg
