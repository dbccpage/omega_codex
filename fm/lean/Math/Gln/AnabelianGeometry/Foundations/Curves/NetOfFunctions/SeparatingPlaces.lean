import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.SeparatingPlacesStatement
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.VeryAmpleDivisor

namespace PadicSections
namespace G

open PadicSections.B

theorem exists_nonconstant_of_adjoin_pair_eq_top {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F)
    {u v : F} (huv : IntermediateField.adjoin k ({u, v} : Set F) = ⊤) :
    ∃ w ∈ ({u, v} : Set F), w ∉ Set.range (algebraMap k F) := by
  by_contra hc
  push Not at hc
  have hle : IntermediateField.adjoin k ({u, v} : Set F) ≤ ⊥ :=
    IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.mem_bot.2 (hc z hz)
  obtain ⟨t, ht, -⟩ := hF.2.1
  have htb : t ∈ (⊥ : IntermediateField k F) := hle (huv ▸ IntermediateField.mem_top)
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 htb
  exact ht (isAlgebraic_algebraMap c)

theorem generatorsSeparatePlaces_holds (k F : Type) [Field k] [Field F] [Algebra k F] : PadicSections.G.GeneratorsSeparatePlaces k F := by
  intro hF hk u v huv
  have : IsAlgClosed k := hk
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨n, G, E, hE, hsep⟩ := exists_family_separating_places (k := k) hF
  have hrs : ∀ i, ∃ r ∈ Algebra.adjoin k ({u, v} : Set F),
      ∃ s ∈ Algebra.adjoin k ({u, v} : Set F), G i = r / s :=
    fun i => IntermediateField.mem_adjoin_iff_div.1 (huv ▸ IntermediateField.mem_top)
  choose r hr s hs hGi using hrs
  have hZ : (⋃ i, {x : HPlace k F | s i ≠ 0 ∧ x.1.valuation (s i) < 1}).Finite :=
    Set.finite_iUnion fun i => by
      by_cases h0 : s i = 0
      · simp [h0]
      · obtain ⟨D, hD⟩ := hdiv _ h0
        exact (finite_places_valuation_lt_one₄ hunif hD).subset fun x hx => hx.2
  obtain ⟨w, hw, hwc⟩ := exists_nonconstant_of_adjoin_pair_eq_top hF huv
  have hW : (⋃ y ∈ E, ⋃ a ∈ {a : k | y.1.valuation (w - algebraMap k F a) < 1},
      {x : HPlace k F | x.1.valuation (w - algebraMap k F a) < 1}).Finite := by
    refine hE.biUnion fun y _ => ?_
    refine Set.Subsingleton.finite (fun a ha a' ha' => value_at_place_unique₄ y ha ha') |>.biUnion fun a _ => ?_
    have h0 : w - algebraMap k F a ≠ 0 := fun h => hwc ⟨a, (sub_eq_zero.1 h).symm⟩
    obtain ⟨D, hD⟩ := hdiv _ h0
    exact finite_places_valuation_lt_one₄ hunif hD
  refine (hE.union (hZ.union hW)).subset ?_
  rintro x ⟨x', hne, a, b, hux, hvx, hux', hvx'⟩
  have hsub : Algebra.adjoin k ({u, v} : Set F) ≤ CommonValueSubalgebra x x' := by
    refine Algebra.adjoin_le ?_
    rintro z (rfl | rfl)
    · exact ⟨a, hux, hux'⟩
    · exact ⟨b, hvx, hvx'⟩
  by_cases hxE : x ∈ E
  · exact Or.inl hxE
  right
  by_cases hx'E : x' ∈ E
  · right
    obtain ⟨c, hcx, hcx'⟩ : HasCommonValue x x' w :=
      hsub (Algebra.subset_adjoin hw)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨x', hx'E, c, hcx', hcx⟩
  left
  obtain ⟨i, hi⟩ := hsep x x' (Ne.symm hne) hxE hx'E
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨i, ?_, ?_⟩
  · intro h0
    apply hi
    rw [hGi i, h0, div_zero]
    exact ⟨0, by simp, by simp⟩
  · by_contra hlt
    obtain ⟨cs, hsx, hsx'⟩ : HasCommonValue x x' (s i) := hsub (hs i)
    obtain ⟨cr, hrx, hrx'⟩ : HasCommonValue x x' (r i) := hsub (hr i)
    by_cases hc0 : cs = 0
    · subst hc0
      exact hlt (by simpa using hsx)
    · apply hi
      rw [hGi i]
      exact ⟨cr / cs, valuation_div_sub_const_div_lt_one x hc0 hrx hsx, valuation_div_sub_const_div_lt_one x' hc0 hrx' hsx'⟩

end G
end PadicSections
