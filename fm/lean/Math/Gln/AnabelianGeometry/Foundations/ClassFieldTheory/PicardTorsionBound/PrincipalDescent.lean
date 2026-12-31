import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.DivisorPullback
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.InjectivityReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PrincipalDivisorDescent

open B DivisorConorm

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_prin_of_upHom_mem_prin (hK : IsFunField ka K) (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (D : HDiv ka K)
    (hD0 : D.deg = 0) (hup : upHom hK D ∈ Prin (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) : D ∈ Prin ka K := by
  obtain ⟨h, hh0, hd⟩ := hup
  have hmem : h⁻¹ ∈ LSp (ConormDivisor ka K constExtPlacesCard_holds hK D) := by
    rw [mem_riemannRochSpace_iff_inL₃]
    intro W t ht
    have hv : W.1.valuation h⁻¹ = W.1.valuation t ^ (-(upHom hK D W)) := by
      rw [map_inv₀, hd W t ht, zpow_neg]
    exact hv.le
  have : IsAlgClosed (closureConstantSubfield ka K) := isAlgClosed_closureConstantSubfield ka K
  have hF := constantExtension_isFunField ka K hK
  have : FiniteDimensional (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) :=
    PadicSections.K.riemannRochSpaceFiniteDim_holds _ _ hF _
  obtain ⟨hfD, hrank⟩ := finrank_LSp_conormDivisor hK D
  have hpos : 0 < Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨h⁻¹, hmem⟩, by simpa using hh0⟩
  rw [hrank] at hpos
  obtain ⟨⟨f, hfL⟩, hf0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hf0' : f ≠ 0 := fun e => hf0 (Subtype.ext e)
  rw [mem_riemannRochSpace_iff_inL₃] at hfL
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 f hf0'
  have hEdeg := hB.2.2.2.2.2.1 f E hf0' hE
  have hge : ∀ V, 0 ≤ (E + D) V := by
    intro V
    obtain ⟨t, ht⟩ := hB.1 V
    have h1 := hfL V t ht
    rw [hE V t ht] at h1
    have ht0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
    have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 h1
    rw [Finsupp.add_apply]; linarith
  have hsum : (E + D).deg = 0 := by
    have := map_add (degHom ka K) E D
    show degHom ka K (E + D) = 0
    rw [this]
    show E.deg + D.deg = 0
    rw [hEdeg, hD0, add_zero]
  have hzero : E + D = 0 := by
    have hterms : ∀ V ∈ (E + D).support, (E + D) V * (V.deg : ℤ) = 0 := by
      have hnn : ∀ V ∈ (E + D).support, 0 ≤ (E + D) V * (V.deg : ℤ) :=
        fun V _ => mul_nonneg (hge V) (Nat.cast_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    ext V
    by_cases hV : V ∈ (E + D).support
    · have := hterms V hV
      have hdeg : (1 : ℤ) ≤ V.deg := by exact_mod_cast (hB.2.2.2.2.2.2.1 V).1
      rcases mul_eq_zero.1 this with h | h
      · simpa using h
      · omega
    · simpa using hV
  have hDE : D = -E := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hzero
  rw [hDE]
  exact (Prin ka K).neg_mem ⟨f, hf0', hE⟩

end PrincipalDivisorDescent
end G
end PadicSections
