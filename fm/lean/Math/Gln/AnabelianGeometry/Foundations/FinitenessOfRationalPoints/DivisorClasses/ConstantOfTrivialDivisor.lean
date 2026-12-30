import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

namespace PadicSections
namespace B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem CutNOPushK_nonunit {q : F} (hq : Transcendental K q) (b : F)
    (hb : b ∈ Algebra.adjoin K {q}) : q * b ≠ 1 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  intro h
  have h0 : Polynomial.aeval q (Polynomial.X * p - 1) = 0 := by
    simp only [map_sub, map_mul, Polynomial.aeval_X, map_one]
    simpa using sub_eq_zero.2 h
  apply hq
  refine ⟨Polynomial.X * p - 1, ?_, h0⟩
  intro he
  have := congrArg (fun r => Polynomial.coeff r 0) he
  simp at this

theorem CutNOPushK_place {q : F} (hq : Transcendental K q) :
    ∃ V : HPlace K F, V.1.valuation q < 1 := by
  let A : Subring F := (Algebra.adjoin K {q}).toSubring
  have hqA : q ∈ A := Algebra.subset_adjoin (Set.mem_singleton q)
  let I : Ideal A := Ideal.span {⟨q, hqA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
    have := congrArg Subtype.val hb
    exact CutNOPushK_nonunit hq b.1 b.2 (by rw [mul_comm]; simpa using this)
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hqB : q ∈ B.nonunits := hIB ⟨⟨q, hqA⟩, Ideal.subset_span (Set.mem_singleton _), rfl⟩
  have hK : ∀ c : K, algebraMap K F c ∈ B := fun c =>
    hAB (Subalgebra.algebraMap_mem (Algebra.adjoin K {q}) c)
  have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0]; exact isAlgebraic_zero)
  have hv : B.valuation q < 1 := (ValuationSubring.mem_nonunits_iff B).1 hqB
  have hne : B ≠ ⊤ := by
    intro htop
    have hm : q⁻¹ ∈ B := htop ▸ ValuationSubring.mem_top _
    have h1 := (B.valuation_le_one_iff _).2 hm
    rw [map_inv₀] at h1
    have h2 : B.valuation q ≠ 0 := (Valuation.ne_zero_iff _).2 hq0
    exact absurd (mul_lt_one_of_lt_of_le hv h1) (by rw [mul_inv_cancel₀ h2]; exact lt_irrefl 1)
  exact ⟨⟨B, hK, hne⟩, hv⟩

theorem CutNOPushK_const (hF : IsFunField K F) {u : F} (hu : IsDivOf K F u 0) :
    u ∈ Set.range (algebraMap K F) := by
  by_contra hc
  have ht : Transcendental K u := fun ha => hc (hF.2.2 u ha)
  obtain ⟨V, hV⟩ := CutNOPushK_place ht
  obtain ⟨t, htu⟩ := PadicSections.V.Sec4RUnifB_unif.{0} K F hF V
  have h1 := hu V t htu
  rw [Finsupp.zero_apply, zpow_zero] at h1
  exact (lt_irrefl _) (h1 ▸ hV)

end B
end PadicSections
