import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.SimpleDivisor
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.CoordinatewisePlaces
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.PicardDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace SimplePoleDegree

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_simple (hk : IsAlgClosed k) (hF : IsFunField k F) (A B : HPlace k F) :
    HDiv.deg (Finsupp.single A (1:ℤ) - Finsupp.single B 1 : HDiv k F) = 0 := by
  haveI := hk
  rw [deg_eq_sum_of_isAlgClosed hF, Finsupp.sum_sub_index (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

theorem not_alg (hF : IsFunField k F) {f : F} (V : HPlace k F) (hV : f ∉ V.1) : ¬ IsAlgebraic k f := by
  intro h
  obtain ⟨c, rfl⟩ := hF.2.2 f h
  exact hV (V.2.1 c)

theorem mem_single (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {A B : HPlace k F} (hAB : A ≠ B)
    {f : F} (hf : IsDivOf k F f (Finsupp.single A 1 - Finsupp.single B 1)) :
    f ∈ LSp (Finsupp.single B (1:ℤ) : HDiv k F) := by
  have h := (OnePlaceRiemannRochSpace.mem_L_iff (K := k) B 1 f).2 ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
  · simpa using h
  · exact (W.1.valuation_le_one_iff f).2 (((SimplePoleMembership.mem_simple hu hAB hf W).1).2 hW)
  · rw [hf B t ht]
    have e : ((Finsupp.single A (1:ℤ) - Finsupp.single B 1 : HDiv k F) B) = -1 := by
      simp [Finsupp.single_apply, hAB]
    rw [e]

theorem part3 (hk : IsAlgClosed k) (hF : IsFunField k F) (hg : IsGenus k F 0) (P P₀ : HPlace k F)
    (hne : P ≠ P₀) : ∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f ∧ IntermediateField.adjoin k {f} = ⊤ := by
  haveI := hk
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨f, hf0, hfE⟩ := mem_prin_of_genus_zero_of_deg_zero hF hg (deg_simple hk hF P P₀)
  have hm := SimplePoleMembership.mem_simple hu hne hfE
  refine ⟨f, ⟨hf0, fun V => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [(hm V).1, not_not]
  · rw [(hm V).2, not_not]
  · have h1 : UltralimitFunctionField.functionDegree₂ k F f ≤ 1 := by
      have := MarkedCurveModel.UltraproductLimitPlaces.fdeg_le_sum_toNat_of_mem_LSp hk hF ![P₀] ![1] (f := f) (by simpa using mem_single hu hne hfE)
      simpa using this
    have hnot : f ∉ P₀.1 := fun h => ((hm P₀).1.1 h) rfl
    have h2 := UltralimitFunctionField.functionDegree_pos_of_not_isAlgebraic hk hF hg (not_alg hF P₀ hnot)
    have h3 : UltralimitFunctionField.functionDegree₂ k F f = 1 := by omega
    exact IntermediateField.finrank_eq_one_iff_eq_top.1 h3

end SimplePoleDegree
end G
end PadicSections
