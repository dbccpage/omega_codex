import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SliceDimensionBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SectionSpanBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.LinearIndependenceDescent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.EquivariantSpan

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductSectionBound

open ThetaProductFreezeSecond

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem p13 (hS0a : S0a) (hS0b : S0b) : Statements₆.ThetaProductThirteenthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT'
  obtain ⟨-, c2, c3, -⟩ := c0_of p K k Ω hp hU
  obtain ⟨C1, hC1⟩ := hT.o13
  obtain ⟨C2, hC2⟩ := hT'.o13
  refine ⟨max C1 C2, fun L n A hL hA hn => ?_⟩
  have hA1 : T.IsFixedOverSubfield L A.1 := ThetaProductFixedPoints.fx_fst_of_fx_prod T T' L A hA
  have hA2 : T'.IsFixedOverSubfield L A.2 := ThetaProductFixedPoints.fx_snd_of_fx_prod T T' L A hA
  obtain ⟨W1, hW1f, hW1b, hW1⟩ := ThetaSectionSpanBound.exists_finrank_le_sections_subset hS0b hp hU T hT C1 hC1 L hL n hn A.1 hA1
  obtain ⟨W2, hW2f, hW2b, hW2⟩ := ThetaSectionSpanBound.exists_finrank_le_sections_subset hS0b hp hU T' hT' C2 hC2 L hL n hn A.2 hA2
  let V : Submodule Ω (T.M × T'.M → Ω) := Submodule.span Ω ((ThetaVarietyData.prod T T').Sec L n A)
  have hV : ∀ g ∈ V, (∀ y, (fun x => g (x, y)) ∈ W1) ∧ ∀ x, (fun y => g (x, y)) ∈ W2 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro f hf
      refine ⟨fun y => ?_, fun x => ?_⟩
      · obtain ⟨L2, hL2, hfx⟩ := hT'.o5h y
        obtain ⟨L', hL', hle, -⟩ := c3 L L2 hL.2 hL2.2
        exact hW1 L' hL' (le_sup_left.trans hle) (ThetaSectionSlices.sec_slice1 hS0a hS0b hp hU T T' hT hT'
          L L' hL hL' (le_sup_left.trans hle) n hn A hA f hf y (isRationalPoint_of_le T' (le_sup_right.trans hle) hfx))
      · obtain ⟨L2, hL2, hfx⟩ := hT.o5h x
        obtain ⟨L', hL', hle, -⟩ := c3 L L2 hL.2 hL2.2
        exact hW2 L' hL' (le_sup_left.trans hle) (ThetaSectionSlices.sec_slice2 hS0a hS0b hp hU T T' hT hT'
          L L' hL hL' (le_sup_left.trans hle) n hn A hA f hf x (isRationalPoint_of_le T (le_sup_right.trans hle) hfx))
    · exact ⟨fun y => W1.zero_mem, fun x => W2.zero_mem⟩
    · intro f g' _ _ h1 h2
      exact ⟨fun y => W1.add_mem (h1.1 y) (h2.1 y), fun x => W2.add_mem (h1.2 x) (h2.2 x)⟩
    · intro a f _ h1
      exact ⟨fun y => W1.smul_mem a (h1.1 y), fun x => W2.smul_mem a (h1.2 x)⟩
  obtain ⟨hVf, hVb⟩ := SliceSpanDimensionBound.slices_bound W1 W2 V hV
  set P := Submodule.span L ((ThetaVarietyData.prod T T').Sec L n A) with hPdef
  have hPV : ∀ g ∈ P, g ∈ V := fun g hg =>
    (Submodule.span_le_restrictScalars L Ω ((ThetaVarietyData.prod T T').Sec L n A)) hg
  have hfixL : ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L :=
    fun a ha => (c2 L hL).2 a ha
  have hr : Module.rank L P ≤ (Module.finrank Ω V : Cardinal) := by
    apply _root_.rank_le
    intro s li
    let g : s → (ThetaVarietyData.prod T T').M → Ω := fun i => ((i : P) : (ThetaVarietyData.prod T T').M → Ω)
    have lg : LinearIndependent L g := li.map' P.subtype P.ker_subtype
    have lo : LinearIndependent Ω g :=
      LinearIndependenceDescent.descent L hfixL (fun σ X => σ • X) (fun σ y => ⟨σ⁻¹ • y, smul_inv_smul σ y⟩)
        (P : Set ((ThetaVarietyData.prod T T').M → Ω))
        (fun σ hσ => ThetaProductEquivariantSpan.equiv_span hS0a hp hU T T' hT hT' L hL n hn A hA σ hσ)
        g (fun i => (i : P).2) lg
    let g' : s → V := fun i => ⟨g i, hPV _ (i : P).2⟩
    have lo' : LinearIndependent Ω g' := LinearIndependent.of_comp V.subtype lo
    have := lo'.fintype_card_le_finrank
    simpa using this
  have hPf : Module.Finite L P :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0)
  refine ⟨hPf, (Module.finrank_le_of_rank_le hr).trans (hVb.trans ?_)⟩
  rw [pow_add]
  refine Nat.mul_le_mul (hW1b.trans ?_) (hW2b.trans ?_)
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right n (le_max_left _ _)) h
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right n (le_max_right _ _)) h'

end ThetaProductSectionBound

end PadicSections.G.ThetaVarieties
