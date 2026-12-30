import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.CountFiniteSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ProductsFromTransfers

theorem finite_support_order_sub_count (l l' : List ℂ) (p : Multiset ℂ) (Q : ℂ) (hQ : Q ≠ 0) (o : ℂ → ℤ)
    (ho : ∀ z ≠ 0, o z = (l.count z : ℤ) - l.count (z / Q) - p.count z) :
    {z : ℂ | z ≠ 0 ∧ (fun y : ℂ => o y - ((l'.count y : ℤ) - l'.count (y / Q))) z ≠ 0}.Finite := by
  refine (List.finite_toSet (l ++ l.map (· * Q) ++ p.toList ++ l' ++ l'.map (· * Q))).subset ?_
  rintro z ⟨hz, hC⟩
  by_contra hn
  simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, Multiset.mem_toList, not_or] at hn
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hn
  apply hC
  have e2 : l.count (z / Q) = 0 := List.count_eq_zero_of_not_mem fun h => h2 ⟨_, h, div_mul_cancel₀ z hQ⟩
  have e5 : l'.count (z / Q) = 0 := List.count_eq_zero_of_not_mem fun h => h5 ⟨_, h, div_mul_cancel₀ z hQ⟩
  simp only [ho z hz, List.count_eq_zero_of_not_mem h1, e2, Multiset.count_eq_zero_of_notMem h3,
    List.count_eq_zero_of_not_mem h4, e5]
  simp

end GeneralLinearForms.Proofs₂.CountFiniteSupport
