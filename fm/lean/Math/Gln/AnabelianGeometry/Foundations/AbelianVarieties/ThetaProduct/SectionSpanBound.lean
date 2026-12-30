import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SlicesOfSections

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaSectionSpanBound

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

open ThetaProductFreezeSecond

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finrank_span_le_finrank_span_subfield (M : Type) (L : IntermediateField K Ω) (s : Set (M → Ω))
    [Module.Finite L (Submodule.span L s)] :
    FiniteDimensional Ω (Submodule.span Ω s) ∧
      Module.finrank Ω (Submodule.span Ω s) ≤ Module.finrank L (Submodule.span L s) := by
  set P := Submodule.span L s
  haveI : Module.Free L P := Module.Free.of_divisionRing L P
  let b := Module.finBasis L P
  have hle : Submodule.span Ω s ≤ Submodule.span Ω (Set.range fun i => (b i : M → Ω)) := by
    rw [Submodule.span_le]
    intro f hf
    have e := congrArg Subtype.val (b.sum_repr ⟨f, Submodule.subset_span hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    rw [SetLike.mem_coe, ← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI := FiniteDimensional.span_of_finite Ω (Set.finite_range fun i => (b i : M → Ω))
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
  simp

theorem exists_finrank_le_sections_subset (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (C : ℕ) (hC : ∀ L n A, IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L A → 2 ≤ n →
      Module.Finite L (Submodule.span L (T.Sec L n A)) ∧
        Module.finrank L (Submodule.span L (T.Sec L n A)) ≤ (C * n) ^ h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n) (A1 : T.M) (hA1 : T.IsFixedOverSubfield L A1) :
    ∃ W : Submodule Ω (T.M → Ω), FiniteDimensional Ω W ∧ Module.finrank Ω W ≤ (C * n) ^ h ∧
      ∀ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' → L ≤ L' → T.Sec L' n A1 ⊆ W := by
  obtain ⟨-, -, c3, -⟩ := c0_of p K k Ω hp hU
  let S : IntermediateField K Ω → Submodule Ω (T.M → Ω) := fun L' => Submodule.span Ω (T.Sec L' n A1)
  have hS : ∀ L', IsAlgClosedFiniteTrdeg L' → L ≤ L' → FiniteDimensional Ω (S L') ∧ Module.finrank Ω (S L') ≤ (C * n) ^ h := by
    intro L' hL' hLL
    obtain ⟨hf, hb⟩ := hC L' n A1 hL' (isRationalPoint_of_le T hLL hA1) hn
    obtain ⟨h1, h2⟩ := finrank_span_le_finrank_span_subfield T.M L' (T.Sec L' n A1)
    exact ⟨h1, h2.trans hb⟩
  have hmono : ∀ L1 L2, IsAlgClosedFiniteTrdeg L1 → IsAlgClosedFiniteTrdeg L2 → L ≤ L1 → L1 ≤ L2 → S L1 ≤ S L2 := by
    intro L1 L2 hL1 hL2 h1 h12
    apply Submodule.span_mono
    intro f hf
    exact (hS0b p K k Ω hp hU h T hT L1 hL1 n A1 f hn (isRationalPoint_of_le T h1 hA1) hf).2.1 L2 hL2 h12
  let vals : Set ℕ := {m | ∃ L', IsAlgClosedFiniteTrdeg L' ∧ L ≤ L' ∧ Module.finrank Ω (S L') = m}
  have hne : vals.Nonempty := ⟨_, L, hL, le_rfl, rfl⟩
  have hbdd : BddAbove vals := ⟨(C * n) ^ h, by rintro m ⟨L', hL', hLL, rfl⟩; exact (hS L' hL' hLL).2⟩
  obtain ⟨L0, hL0, hLL0, hm⟩ := Nat.sSup_mem hne hbdd
  haveI := (hS L0 hL0 hLL0).1
  refine ⟨S L0, (hS L0 hL0 hLL0).1, (hS L0 hL0 hLL0).2, fun L' hL' hLL' => ?_⟩
  obtain ⟨L2, hL2, hle2, -⟩ := c3 L0 L' hL0.2 hL'.2
  have h02 : L0 ≤ L2 := le_sup_left.trans hle2
  have h'2 : L' ≤ L2 := le_sup_right.trans hle2
  haveI := (hS L2 hL2 (hLL0.trans h02)).1
  have heq : S L0 = S L2 := Submodule.eq_of_le_of_finrank_le (hmono L0 L2 hL0 hL2 hLL0 h02)
    (by rw [hm]; exact le_csSup hbdd ⟨L2, hL2, hLL0.trans h02, rfl⟩)
  intro f hf
  have : f ∈ S L2 := hmono L' L2 hL' hL2 hLL' h'2 (Submodule.subset_span hf)
  rw [heq]; exact this

end ThetaSectionSpanBound

end PadicSections.G.ThetaVarieties
