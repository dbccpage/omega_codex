import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.CompositumUniversalProperty
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

theorem compositum_existsUnique_ringHom_comp {K A A' : Type} [Field K] [Field A] [Field A'] [Algebra K A] (σ : K →+* A')
    (d : ℕ) (hd : 1 ≤ d) (hA : Module.finrank K A = d)
    (hB : @Module.finrank K A' _ _ σ.toAlgebra.toModule = d + 1)
    [Algebra.IsSeparable K A] (hsB : @Algebra.IsSeparable K A' _ _ σ.toAlgebra) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (G1 : A →+* M) (G2 : A' →+* M),
      (∀ x, G1 (algebraMap K A x) = algebraMap K M x) ∧ (∀ x, G2 (σ x) = algebraMap K M x) ∧
      (∀ x : M, x ∈ Subring.closure (Set.range G1 ∪ Set.range G2)) ∧
      FiniteDimensional K M ∧ Module.finrank K M = d * (d + 1) ∧ Algebra.IsSeparable K M ∧
      ∀ (M' : Type) [Field M'] (j1 : A →+* M') (j2 : A' →+* M'), j1.comp (algebraMap K A) = j2.comp σ →
        ∃! ph : M →+* M', ph.comp G1 = j1 ∧ ph.comp G2 = j2 := by
  letI : Algebra K A' := σ.toAlgebra
  obtain ⟨M, _, _, g1, g2, hgen, hfin, hn, huniv⟩ := exists_compositum_universal (K := K) (A := A) (B := A') d hd hA hB
  have hsep : Algebra.IsSeparable K M := by
    rw [← separableClosure.eq_top_iff, eq_top_iff]
    intro x _
    have hle : Subring.closure (Set.range g1 ∪ Set.range g2) ≤
        (separableClosure K M).toSubalgebra.toSubring := by
      rw [Subring.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (mem_separableClosure_iff).2
          (IsSeparable.map g1 g1.toRingHom.injective (Algebra.IsSeparable.isSeparable K a))
      · exact (mem_separableClosure_iff).2
          (IsSeparable.map g2 g2.toRingHom.injective (Algebra.IsSeparable.isSeparable K a))
    exact hle (hgen x)
  refine ⟨M, inferInstance, inferInstance, g1.toRingHom, g2.toRingHom, fun x => g1.commutes x,
    fun x => g2.commutes x, hgen, hfin, hn, hsep, ?_⟩
  intro M' _ j1 j2 hj
  exact huniv M' j1 j2 hj

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem transcendental_adjoinSimple_gen₂ {f : L} (hf : Transcendental k f) :
    Transcendental k (IntermediateField.AdjoinSimple.gen k f) := by
  intro h
  apply hf
  have := h.algHom (IntermediateField.val (IntermediateField.adjoin k {f}))
  simpa using this

theorem adjoin_adjoinSimple_gen_eq_top (f : L) :
    IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f} = ⊤ := by
  have hm : (IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f}).map
      (IntermediateField.val (IntermediateField.adjoin k {f})) = IntermediateField.adjoin k {f} := by
    rw [IntermediateField.adjoin_map]; simp
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : L) ∈ (IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f}).map
      (IntermediateField.val (IntermediateField.adjoin k {f})) := by rw [hm]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

theorem isFunField_adjoin_of_transcendental (hL : B.IsFunField k L) {f : L} (hf : Transcendental k f) :
    B.IsFunField k (IntermediateField.adjoin k {f}) := by
  refine ⟨?_, ⟨_, transcendental_adjoinSimple_gen₂ hf, ?_⟩, ?_⟩
  · rw [← adjoin_adjoinSimple_gen_eq_top f]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _)
  · refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f} := by
      rw [adjoin_adjoinSimple_gen_eq_top f]; trivial
    have := isAlgebraic_algebraMap (R := IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f})
      (A := IntermediateField.adjoin k {f}) ⟨x, hx⟩
    simpa using this
  · intro a ha
    obtain ⟨c, hc⟩ := hL.2.2 (a : L) (ha.algHom (IntermediateField.val _))
    exact ⟨c, Subtype.ext (by simpa using hc)⟩

theorem valuation_ne_zero_of_isUnif₃ {K F : Type} [Field K] [Field F] [Algebra K F] (V : B.HPlace K F) (t : F)
    (ht : B.IsUnif V t) : V.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (eq_top_iff.2 fun y _ => hc y)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have hlt : V.1.valuation x⁻¹ < 1 := by
    rcases V.1.mem_or_inv_mem x with h | h
    · exact absurd h hx
    · rw [map_inv₀]
      have : 1 < V.1.valuation x := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
      exact inv_lt_one_of_one_lt₀ this
  have := ht.2 x⁻¹ hlt
  rw [h0, le_zero_iff, map_eq_zero] at this
  exact inv_ne_zero hx0 this

end G
end PadicSections
