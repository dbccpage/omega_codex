import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Constants

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def LinearMapOfSmulAdd (l : C.F → Ω) (hl : ∀ (b : Ω) (x y : C.F), l (b • x + y) = b * l x + l y) :
    C.F →ₗ[Ω] Ω where
  toFun := l
  map_add' x y := by
    have := hl 1 x y; rwa [one_smul, one_mul] at this
  map_smul' b x := by
    have h0 : l 0 = 0 := by
      have := hl 1 0 0; rw [one_smul, one_mul, add_zero] at this
      exact left_eq_add.1 this
    have := hl b x 0; rw [add_zero, h0, add_zero] at this; exact this

theorem ker_le_span_inter_functionSubfieldOver (L : IntermediateField K Ω) (U : Submodule Ω C.F)
    (hU : U = Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L)) {ι : Type} (l : ι → C.F → Ω)
    (hl : ∀ i (b : Ω) (x y : C.F), l i (b • x + y) = b * l i x + l i y)
    (hlL : ∀ i, ∀ x ∈ U, x ∈ C.FunctionSubfieldOver L → l i x ∈ L) (u : C.F) (hu : u ∈ U) (hz : ∀ i, l i u = 0) :
    u ∈ Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L ∩ {x | ∀ i, l i x = 0}) := by
  have hu' := hu
  rw [hU, Submodule.mem_span_set'] at hu'
  obtain ⟨n, a, s, hs⟩ := hu'
  set bL := Module.Basis.ofVectorSpace L Ω
  set I := Finset.univ.biUnion fun k => (bL.repr (a k)).support
  have hsm : ∀ (c : L) (w : Ω), c • w = (c : Ω) * w := fun c w => rfl
  have ha : ∀ k, a k = ∑ β ∈ I, ((bL.repr (a k) β : L) : Ω) * bL β := by
    intro k
    conv_lhs => rw [← bL.linearCombination_repr (a k), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (show (bL.repr (a k)).support ⊆ I from fun β hβ =>
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hβ⟩)
      (fun β c => c • bL β) (fun β _ => zero_smul _ _)]
    rfl
  set w : _ → C.F := fun β => ∑ k, ((bL.repr (a k) β : L) : Ω) • (s k : C.F) with hw
  have hwmem : ∀ β, w β ∈ U ∧ w β ∈ C.FunctionSubfieldOver L := by
    intro β
    constructor
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (s k).2.1
    · refine Subfield.sum_mem _ fun k _ => ?_
      rw [Algebra.smul_def]
      exact Subfield.mul_mem _ (C.algebraMap_mem_functionSubfieldOver L (bL.repr (a k) β).2) (s k).2.2
  have hue : u = ∑ β ∈ I, bL β • w β := by
    rw [← hs]
    calc ∑ k, a k • (s k : C.F)
        = ∑ k, ∑ β ∈ I, (((bL.repr (a k) β : L) : Ω) * bL β) • (s k : C.F) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [ha k]
          rw [Finset.sum_smul]
      _ = ∑ β ∈ I, ∑ k, (((bL.repr (a k) β : L) : Ω) * bL β) • (s k : C.F) := Finset.sum_comm
      _ = ∑ β ∈ I, bL β • w β := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hw]; simp only [Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
  have hwz : ∀ β ∈ I, ∀ i, l i (w β) = 0 := by
    intro β hβ i
    set Λ := C.LinearMapOfSmulAdd (l i) (hl i)
    have hm : ∀ β, l i (w β) ∈ L := fun β => hlL i _ (hwmem β).1 (hwmem β).2
    have hsum : ∑ β ∈ I, (⟨l i (w β), hm β⟩ : L) • bL β = 0 := by
      have h1 : Λ u = 0 := hz i
      rw [hue, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hsm, map_smul, smul_eq_mul, mul_comm]; rfl
    have := linearIndependent_iff'.1 bL.linearIndependent I _ hsum β hβ
    exact congrArg Subtype.val this
  rw [hue]
  refine Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨(hwmem β).1, (hwmem β).2⟩, hwz β hβ⟩

end Cv

end PadicSections.G.ThetaVarieties
