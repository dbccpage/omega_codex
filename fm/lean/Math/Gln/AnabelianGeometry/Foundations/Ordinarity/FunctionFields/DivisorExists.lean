import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FinitelyManyZeros

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem finite_zeros_of_nonconstant (q : ℕ) (hZF : ZeroCountLeExtensionDegree.{u} q) (hFA : FiniteOverTranscendental₂.{u} q)
    (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] (hq : q.Prime)
    (hF : IsFunField k F) (g : F) (hgc : ∀ c : k, g ≠ algebraMap k F c) :
    {V : HPlace k F | V.1.valuation g < 1}.Finite := by
  have htr : Transcendental k g := fun h => by
    obtain ⟨c, hc⟩ := hF.2.2 g h
    exact hgc c hc.symm
  have hfin := hFA k F hq hF g htr
  by_contra hinf
  set N := Module.finrank (IntermediateField.adjoin k {g}) F
  set emb := (Set.Infinite.natEmbedding _ hinf)
  have hinj : Function.Injective fun i : Fin (N + 1) => (emb i).1 := by
    intro i j h
    exact Fin.ext (emb.injective (Subtype.ext h))
  have := hZF k F hq hF g hgc hfin (N + 1) (fun i => (emb i).1) hinj (fun i => (emb i).2)
  omega

theorem existsPrincipalDivisorImplication_holds (q : ℕ) : ExistsPrincipalDivisorImplication.{u} q := by
  intro hZF hFA hDA k F _ _ _ _ _ hq hF f hf0
  classical
  by_cases hcst : ∃ c : k, f = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := fun h => hf0 (by rw [h, map_zero])
    refine ⟨0, fun V t _ => ?_⟩
    rw [Finsupp.coe_zero, Pi.zero_apply, zpow_zero, place_valuation_algebraMap_eq_one₂₄ V hc]
  push Not at hcst
  have hcst' : ∀ c : k, f⁻¹ ≠ algebraMap k F c := by
    intro c h
    apply hcst c⁻¹
    rw [map_inv₀, ← h, inv_inv]
  have h1 := finite_zeros_of_nonconstant q hZF hFA k F hq hF f hcst
  have h2 := finite_zeros_of_nonconstant q hZF hFA k F hq hF f⁻¹ hcst'
  choose T hT hTd using fun V : HPlace k F => hDA k F hq hF V
  choose E hE using fun V : HPlace k F => hTd V f hf0
  have hsupp : Function.support E ⊆
      {V : HPlace k F | V.1.valuation f < 1} ∪ {V : HPlace k F | V.1.valuation f⁻¹ < 1} := by
    intro V hV
    rw [Function.mem_support] at hV
    have hne : V.1.valuation f ≠ 1 := by
      intro h
      apply hV
      have h0 : 0 < V.1.valuation (T V) := zero_lt_iff.2 (valuation_uniformizer_ne_zero₅ V (hT V))
      apply zpow_right_injective₀ h0 (hT V).1.ne
      simp only
      rw [zpow_zero, ← hE V, h]
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl h
    · right
      show V.1.valuation f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  refine ⟨Finsupp.ofSupportFinite E ((h1.union h2).subset hsupp), fun V t ht => ?_⟩
  have hvt : V.1.valuation t = V.1.valuation (T V) :=
    le_antisymm ((hT V).2 t ht.1) (ht.2 _ (hT V).1)
  rw [Finsupp.ofSupportFinite_coe, hvt]
  exact hE V

end Z
end PadicSections
