import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.Separable

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IntermediateField HE KummerReductionSourceData

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_places_valuation_lt_one_of_adjoin_eq (y t : K) (Fs : Finset k) (th : K) (hMD : IsMonogenicModelData k y Fs th)
    (ht : Transcendental k t) (heq : k⟮t⟯ = k⟮y⟯) :
    {v : ValuationSubring K | (∀ a : k, algebraMap k K a ∈ v) ∧ v.valuation t < 1}.Finite := by
  have h1 := finiteDimensional_adjoin_simple_of_monogenic y Fs th hMD
  have h2 := isSeparable_adjoin_simple_of_monogenic y Fs th hMD
  have : FiniteDimensional k⟮t⟯ K := by rw [heq]; exact h1
  have : Algebra.IsSeparable k⟮t⟯ K := by rw [heq]; exact h2
  exact finite_zeros_valuationSubring t ht

theorem SS_finite_of_MD (y : K) (Fs : Finset k) (th : K) (hMD : IsMonogenicModelData k y Fs th) : (NonUnitPlacesOfTranslates k y Fs).Finite := by
  have hy : Transcendental k y := hMD.1
  have hyi : Transcendental k y⁻¹ := fun h => hy (IsAlgebraic.inv_iff.1 h)
  have hya : ∀ a : k, Transcendental k (y - algebraMap k K a) := fun a h =>
    hy (by simpa using h.add (isAlgebraic_algebraMap a))
  have e1 : k⟮y⁻¹⟯ = k⟮y⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k y)))
      (adjoin_simple_le_iff.2 ?_)
    have := inv_mem (mem_adjoin_simple_self k y⁻¹)
    rwa [inv_inv] at this
  have e2 : ∀ a : k, k⟮y - algebraMap k K a⟯ = k⟮y⟯ := by
    intro a
    refine le_antisymm (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self k y)
      (IntermediateField.algebraMap_mem _ a))) (adjoin_simple_le_iff.2 ?_)
    have := add_mem (mem_adjoin_simple_self k (y - algebraMap k K a))
      (IntermediateField.algebraMap_mem k⟮y - algebraMap k K a⟯ a)
    rwa [sub_add_cancel] at this
  refine (((finite_places_valuation_lt_one_of_adjoin_eq y y Fs th hMD hy rfl).union (finite_places_valuation_lt_one_of_adjoin_eq y y⁻¹ Fs th hMD hyi e1)).union
    (Fs.finite_toSet.biUnion fun a _ => finite_places_valuation_lt_one_of_adjoin_eq y (y - algebraMap k K a) Fs th hMD (hya a)
      (e2 a))).subset ?_
  rintro v ⟨⟨-, hk⟩, hv⟩
  have hinvlt : ∀ x : K, x ∉ v → v.valuation x⁻¹ < 1 := fun x hx => by
    rw [map_inv₀]
    have h1 : 1 < v.valuation x := not_le.1 (fun h => hx ((v.valuation_le_one_iff x).1 h))
    exact (inv_lt_one₀ (zero_lt_one.trans h1)).2 h1
  rcases hv with h | ⟨a, ha, h⟩
  · by_cases hy1 : y ∈ v
    · exact Or.inl (Or.inl ⟨hk, lt_of_le_of_ne ((v.valuation_le_one_iff y).2 hy1) h⟩)
    · exact Or.inl (Or.inr ⟨hk, hinvlt y hy1⟩)
  · by_cases hy1 : y - algebraMap k K a ∈ v
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ha)
        ⟨hk, lt_of_le_of_ne ((v.valuation_le_one_iff _).2 hy1) h⟩)
    · exact Or.inl (Or.inr ⟨hk, hinvlt y fun hy' => hy1 (sub_mem hy' (hk a))⟩)

end

theorem exceptionalPlacesFinite_holds : ExceptionalPlacesFinite := by
  intro p _ K _ X _ y Fs th hMD
  exact SS_finite_of_MD y Fs th hMD

end Hzk
end G
end PadicSections
