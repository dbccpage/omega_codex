import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.IntersectionSum
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

private theorem height_eq_zero_iff_mem_range_algebraMap {k F : Type} [Field k] [Field F] [Algebra k F]
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D)
    (hL : Module.finrank k (LSp (0 : HDiv k F)) = 1) (f : F) :
    ht k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  constructor
  · intro h0
    by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    have hS := height_eq_sum_of_support_subset (k := k) f _ (subset_refl _)
    rw [h0] at hS
    have hnn : ∀ V, 0 ≤ placeOrder₅ k V f := by
      intro V
      by_cases hV : V ∈ (ChosenPrincipalDivisor (k := k) f).support
      · have hsum : ∑ V ∈ (ChosenPrincipalDivisor (k := k) f).support, (-min (placeOrder₅ k V f) 0) = 0 := by
          rw [Finset.sum_neg_distrib]; omega
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => by omega)).1 hsum V hV
        omega
      · rw [placeOrder_eq_zero_of_notMem_support V f hV]
    have hin : ∀ g : F, g ≠ 0 → (∀ V, 0 ≤ placeOrder₅ k V g) → g ∈ LSp (0 : HDiv k F) := by
      intro g hg hV
      apply Submodule.subset_span
      intro V t _
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
      exact (valuation_le_one_iff_placeOrder_nonneg hu hd V hg).2 (hV V)
    have h1 : (1 : F) ∈ LSp (0 : HDiv k F) :=
      hin 1 one_ne_zero fun V => (valuation_le_one_iff_placeOrder_nonneg hu hd V one_ne_zero).1 (by simp)
    have hfL := hin f hf hnn
    have hne : (⟨1, h1⟩ : LSp (0 : HDiv k F)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL ⟨f, hfL⟩
    have e : c • (1 : F) = f := by simpa using congrArg Subtype.val hc
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, e]⟩
  · rintro ⟨c, rfl⟩
    unfold ht
    have h : ∀ V : HPlace k F, max (-placeOrder₅ k V (algebraMap k F c)) 0 = 0 := by
      intro V
      by_cases hc : c = 0
      · rw [hc, map_zero, placeOrder_eq_chosenPrincipalDivisor, chosenPrincipalDivisor_zero]; simp
      have hne : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
      have := (valuation_le_one_iff_placeOrder_nonneg hu hd V hne).1 ((V.1.valuation_le_one_iff _).2 (V.2.1 c))
      omega
    simp only [h, finsum_zero]

theorem ht1_holds : PrincipalDivisorDegreeZero₇ := by
  unfold PrincipalDivisorDegreeZero₇ ForallOddCharFunctionField
  intro p k F _ _ _ _ _ _ hac hF
  have : IsAlgClosed k := hac
  obtain ⟨-, hu, hd, hL, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hP : ∀ D ∈ Prin k F, D.deg = 0 := fun D hD => deg_eq_zero_of_principal hF hD
  exact ⟨fun f hf => ⟨ChosenPrincipalDivisor (k := k) f, isDivOf_chosenPrincipalDivisor hd hf, hP _ ⟨f, hf, isDivOf_chosenPrincipalDivisor hd hf⟩,
      fun V => (placeOrder_eq_chosenPrincipalDivisor V f).symm⟩, hdeg, height_eq_zero_iff_mem_range_algebraMap hu hd hL,
    fun u w huw => ⟨fun V => localIntersection_nonneg hu hd V huw, finite_support_localIntersection u w, finsum_localIntersection_eq_height_add hd hdeg hP huw⟩⟩

end

end Sa
end G
end PadicSections
