import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Alignment.GenericPlace
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FibreBound
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.ValuationChainUnion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.UnitsAndCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FiniteConstantFields
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open PadicSections.B

theorem finite_zeros_of_ne_zero₃ {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunField k F)
    {s : F} (hs : s ≠ 0) : {V : HPlace k F | V.1.valuation s < 1}.Finite := by
  obtain ⟨D, hD, -⟩ := F0Help_div k F inferInstance hF s hs
  refine D.support.finite_toSet.subset fun V hV => ?_
  have h := (fontaineMazurCompatibleSystem₂_lt_iff hF hD V).1 hV
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

theorem boundedFibersConstantExtension_holds : boundedFibersConstantExtension := by
  intro p hp ka1 K1 _ _ _ _ _ hK1 t ht htk
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K1 p := charP_of_injective_algebraMap (algebraMap ka1 K1).injective p
  have : CharP (HE.Cl K1) p := charP_of_injective_algebraMap (algebraMap K1 (HE.Cl K1)).injective p
  letI := constantExtensionAlgebra ka1 K1
  haveI : IsAlgClosed (closureConstantSubfield ka1 K1) := isAlgClosed_closureConstantSubfield ka1 K1
  have hF := constantExtension_isFunField (ka := ka1) (K := K1) hK1
  obtain ⟨f, hf1, hq⟩ : ∃ f : ℕ, 1 ≤ f ∧ Nat.card ka1 = p ^ f := by
    letI := Fintype.ofFinite ka1
    obtain ⟨n, -, hn⟩ := FiniteField.card ka1 p
    exact ⟨n, n.2, by rw [Nat.card_eq_fintype_card, hn]⟩
  have hcst : ∀ c : closureConstantSubfield ka1 K1, ∃ n : ℕ, 1 ≤ n ∧ (c : HE.Cl K1) ^ (p ^ n) = c := by
    intro c
    obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self ka1 K1 c
    rw [hq, ← pow_mul] at hc
    exact ⟨f * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), hc⟩
  let tt : ConstantFieldCompositum₃ ka1 K1 := ⟨t, ht⟩
  have htt : tt ∉ Set.range (algebraMap (closureConstantSubfield ka1 K1) (ConstantFieldCompositum₃ ka1 K1)) := by
    rintro ⟨c, hc⟩
    have h1 : (c : HE.Cl K1) = t := congrArg Subtype.val hc
    obtain ⟨n, hn, hcn⟩ := hcst c
    exact htk ⟨n, hn, by rw [← h1]; exact hcn⟩
  obtain ⟨M, hM⟩ := ChebotarevPoleDivisor.zero_le hF htt
  refine ⟨M, fun w X hinj hX => ?_⟩
  have hw : (w : HE.Cl K1) ∈ closureConstantSubfield ka1 K1 := by
    obtain ⟨m, hm, hwm⟩ := (ConstantFieldCharP.mem_constantField p).1 w.2
    refine Subfield.subset_closure ⟨m, hm, ?_⟩
    rw [hq, ← pow_mul, mul_comm]
    exact ConstantExtensionConjugation.pow_pow_mul_eq_self_of_pow_pow_eq_self₁₁ hwm f
  let cw : closureConstantSubfield ka1 K1 := ⟨w, hw⟩
  set Z := {V : HPlace (closureConstantSubfield ka1 K1) (ConstantFieldCompositum₃ ka1 K1) |
    V.1.valuation (tt - algebraMap (closureConstantSubfield ka1 K1) (ConstantFieldCompositum₃ ka1 K1) cw) < 1} with hZ
  have hZfin : Z.Finite := finite_zeros_of_ne_zero₃ hF (sub_ne_zero.2 (fun h => htt ⟨cw, h.symm⟩))
  haveI : Algebra.IsAlgebraic (ConstantFieldCompositum₃ ka1 K1) (HE.Cl K1) := Algebra.IsAlgebraic.tower_top (K := K1) _
  have hsub : ((X.image (CrossedMapsToPoints.placeBelowCompositum₂ ka1)) : Set (ValuationSubring (ConstantFieldCompositum₃ ka1 K1))) ⊆ Subtype.val '' Z := by
    intro V hV
    rw [Finset.coe_image] at hV
    obtain ⟨u, hu, rfl⟩ := hV
    obtain ⟨hut, hut1⟩ := hX u hu
    refine ⟨⟨CrossedMapsToPoints.placeBelowCompositum₂ ka1 u, fun c => ?_, valuationSubring_comap_ne_top_of_isAlgebraic₃ u hut⟩, ?_, rfl⟩
    · show ((c : HE.Cl K1)) ∈ u
      by_cases h0 : (c : HE.Cl K1) = 0
      · rw [h0]; exact u.zero_mem
      obtain ⟨n, hn, hcn⟩ := hcst c
      rw [← u.valuation_le_one_iff, ConstantFieldValuation.val_const hp u hn hcn h0]
    · show (CrossedMapsToPoints.placeBelowCompositum₂ ka1 u).valuation (tt - algebraMap (closureConstantSubfield ka1 K1) (ConstantFieldCompositum₃ ka1 K1) cw) < 1
      unfold CrossedMapsToPoints.placeBelowCompositum₂
      rw [HR.comap_valuation_lt_one_iff₉]
      exact hut1
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  calc _ ≤ (Subtype.val '' Z).ncard := Set.ncard_le_ncard hsub (hZfin.image _)
    _ ≤ Z.ncard := Set.ncard_image_le hZfin
    _ ≤ M := hM cw

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
