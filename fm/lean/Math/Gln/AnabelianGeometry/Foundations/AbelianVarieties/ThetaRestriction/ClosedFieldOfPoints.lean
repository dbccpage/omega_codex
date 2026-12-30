import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.CoefficientScaling
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace GenericPointReduction

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem rp_eq_self_of_pt
    (hGn2 : ∀ V W : C.CurvePlace₂, (∀ f ∈ C.F₀, f ∈ W.1 → f ∈ V.1 ∧ C.vl V f = C.vl W f) → V = W)
    (L' : IntermediateField K Ω) (hPv : ∀ V : C.CurvePlace₂, C.IsRationalPointOver L' V ↔ ∀ f ∈ C.F₀, f ∈ V.1 → C.vl V f ∈ L')
    (s : Sp Ω) (hs : s.IsSpecializationOver L') (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (h8 : ∀ f ∈ C.FunctionSubfieldOver L', ∀ x : C.CurvePlace₂, (f ∈ (rp x).1 ↔ f ∈ x.1 ∧ C.vl x f ∈ s.w) ∧
      (f ∈ (rp x).1 → s.SpecializesTo₂ (C.vl x f) (C.vl (rp x) f)))
    (W : C.CurvePlace₂) (hW : C.IsRationalPointOver L' W) : rp W = W := by
  apply hGn2
  intro f hf hfW
  have hfL : f ∈ C.FunctionSubfieldOver L' := Subfield.subset_closure (Or.inl hf)
  have hv := (hPv W).1 hW f hf hfW
  have hto := hs _ hv
  obtain ⟨hw, -⟩ := id hto
  have hm := ((h8 f hfL W).1).2 ⟨hfW, hw⟩
  exact ⟨hm, ConstantValueCoefficient.to_fun ((h8 f hfL W).2 hm) hto⟩

theorem gen_not_pt (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hg : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1) :
    ¬ C.IsRationalPointOver L P := by
  rintro ⟨⟨t, htL, ht⟩, -⟩
  have h0 := B.Voc_unif_ne_zero P ht
  have t0 : t ≠ 0 := fun h => h0 (by simp [h])
  have hinv := (P.1.valuation_le_one_iff _).2 (hg t⁻¹ (inv_mem htL))
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h0)] at hinv
  exact absurd ht.1 (not_lt.2 hinv)

theorem ex_cl (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (S : Finset C.CurvePlace₂) : ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ L ≤ L' ∧ ∀ W ∈ S, C.IsRationalPointOver L' W := by
  have : IsAlgClosed Ω := hU.2.2.1
  refine Finset.induction_on S ⟨L, hL, le_rfl, by simp⟩ ?_
  intro W S _ ih
  obtain ⟨L1, hL1, hLL1, hS⟩ := ih
  have hfin := trdeg_pointField_lt_aleph0 hGn hGv hp hU C hC L1 hL1.2 W
  obtain ⟨L2, hL2, hle, -⟩ := TranscendenceDegreeOfClosure.part_c L1 (C.ptF L1 W) hL1.2 hfin
  have h1 : L1 ≤ L2 := le_sup_left.trans hle
  have h2 : C.ptF L1 W ≤ L2 := le_sup_right.trans hle
  refine ⟨L2, hL2, hLL1.trans h1, ?_⟩
  intro V hV
  rcases Finset.mem_insert.1 hV with rfl | hV
  · apply (hPv p K k Ω hp hU C hC L2 V).2
    intro f hf hfV
    exact h2 (placeValue_mem_ptF C L1 V f (Subfield.subset_closure (Or.inl hf)) hfV)
  · have h3 := (hPv p K k Ω hp hU C hC L1 V).1 (hS V hV)
    exact (hPv p K k Ω hp hU C hC L2 V).2 fun f hf hfV => h1 (h3 f hf hfV)

end GenericPointReduction

end PadicSections.G.ThetaVarieties
