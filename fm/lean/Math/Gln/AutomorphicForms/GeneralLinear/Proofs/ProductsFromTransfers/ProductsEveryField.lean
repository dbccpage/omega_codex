import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.ProductsEveryField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers

theorem reachQ : Reach ℚ := fun _ h _ => h ℚ (Or.inl inferInstance)

theorem sol_prime (G : Type) [Group G] (h : (Nat.card G).Prime) : Group.IsSolvable G := by
  have : Fact (Nat.card G).Prime := ⟨h⟩
  have hc : IsCyclic G := isCyclic_of_prime_card rfl
  exact Group.isSolvable_of_comm (fun a b => hc.isMulCommutative.is_comm.comm a b)

theorem main : RecurrencesAndSeparation.St_cs → RecurrencesAndSeparation.St_sq → St_9b → St_evT → St_gen → St_Ev := by
  intro hcs hsq h9b hevT hgen hF0 C hClo hE
  have : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra :=
    (Subsingleton.elim (Algebra.id ℚ) DivisionRing.toRatAlgebra) ▸ IsGalois.self ℚ
  have hCQ : C ℚ := hClo.1 ℚ
  refine ⟨hClo.2, ?_, ?_⟩
  · intro K _ _ hK
    have hPQ : ProductsExactOffLevelPlaces ℚ := h9b hF0 ℚ reachQ {1} ℚ
      (IsCyclotomicExtension.singleton_one_of_algebraMap_bijective Function.surjective_id)
    refine hgen ℚ K (hevT C hClo hE ℚ K hPQ hK) ?_
    intro m hm
    have : NeZero m := ⟨hm⟩
    obtain ⟨K', _, _, _, hcyc⟩ := (hcs K).1 m
    have hCK' : C K' := by
      rcases (hcs K).2 0 {m} K' with ⟨hg, hs⟩ | h0
      · exact hClo.2 K K' hs hK
      · exact absurd h0 (by have := Module.finrank_pos (R := K) (M := K'); omega)
    obtain ⟨F', _, _, aF, aK, hSq, -⟩ := hsq (Module.finrank ℚ K) {m} ℚ K K' hcyc (Or.inr le_rfl)
    obtain rfl : aF = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have hc' : IsCyclotomicExtension {m} ℚ F' := hSq.2.2.1
    have : IsGalois ℚ F' := IsCyclotomicExtension.isGalois {m} ℚ F'
    exact ⟨F', _, _, K', _, _, _, _, aK, _, hSq, hevT C hClo hE F' K' (h9b hF0 ℚ reachQ {m} F' hc') hCK',
      hE K K' hK hCK', hE ℚ K' hCQ hCK'⟩
  · intro k K _ _ _ _ _ _ hk hp
    refine hE k K hk (hClo.2 k K (sol_prime _ ?_) hk)
    rwa [IsGalois.card_aut_eq_finrank]

end GeneralLinearForms.Proofs₂.ProductsEveryField
