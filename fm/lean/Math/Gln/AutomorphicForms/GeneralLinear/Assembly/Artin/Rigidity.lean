import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.ProductsFromTransfers

theorem s_rig : St_rig := by
  intro K E _ _ _ _ _ c6 f S a hf m X hm h y hy hy'
  have : NeZero m := ⟨hm⟩
  obtain ⟨S', hS⟩ := (numberFieldPlaces_aux_holds K E).1 S
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement E (m : 𝓞 E) (Nat.cast_ne_zero.2 hm)
  obtain ⟨_, -, hd⟩ := s_PrimeOrderCharacters_St_dir satakeSystemTheory s_RankinSelbergIntegrals_St_ok0 E (number_field_places_character_statement E) m (S' ∪ T)
    fun v hv => Finset.mem_union_right _ ((hT v).2 hv)
  obtain ⟨-, add, cu, -, -⟩ := s_ProductsFromTransfers_St_a0r E (S' ∪ T)
  obtain ⟨Y, -, -, hY, -⟩ := c6 f
  obtain ⟨A, hA, eA⟩ := (s_ProductsFromTransfers_St_a0 E (S' ∪ T) (res E a)).2
    ⟨Y, fun w hw => hY w _ (hf _ fun e => hw (Finset.mem_union_left _ ((hS w).2 e)))⟩
  obtain ⟨B, hB, eB⟩ : Aut (S' ∪ T) fun y : Pl E => X.map fun χ => χ (Ideal.absNorm y.asIdeal) := by
    clear h
    induction X using Multiset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), fun _ _ => rfl⟩
    | cons χ X ih =>
      have := add _ _ (cu _ (hd χ).1) ih
      convert this using 1
      funext v
      simp [ch]
  have e := s_IsobaricUniqueness_St_uniq satakeSystemTheory s_RankinSelbergIntegrals_St_ok0 E _ A B hA hB
    ((h.and (ev_notMem (S' ∪ T))).mono fun v ⟨h1, h2⟩ => by rw [eA v h2, eB v h2, h1])
  have o : y ∉ S' ∪ T := fun x => (Finset.mem_union.1 x).elim (fun x => hy ((hS y).1 x)) fun x => hy' ((hT y).1 x)
  rw [← eA y o, e, eB y o]

end GeneralLinearForms.LanglandsGroupStatements
