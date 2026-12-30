import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductListMultiplicities
open GeneralLinearForms.GammaMultiplicativity

theorem main : MultiplicityInListProduct := by
  intro A _ L L' η z hL'
  rw [Multiset.bind_map_comm, Multiset.count_bind, Multiset.map_coe, Multiset.sum_coe]
  have : (L'.map fun y => Multiset.count (η, z) ((L : Multiset (A × ℂ)).map fun x => x * y)) = L'.map fun y => L.count (η * y.1⁻¹, z / y.2) := by
    refine List.map_congr_left fun y hy => ?_
    have hy0 := hL' y hy
    have hinj : Function.Injective fun x : A × ℂ => x * y := fun a b h => by
      have h1 : a.1 * y.1 = b.1 * y.1 := congrArg Prod.fst h
      have h2 : a.2 * y.2 = b.2 * y.2 := congrArg Prod.snd h
      exact Prod.ext (mul_right_cancel h1) (mul_right_cancel₀ hy0 h2)
    have e : (η, z) = (fun x : A × ℂ => x * y) (η * y.1⁻¹, z / y.2) := by
      refine Prod.ext ?_ ?_
      · show η = η * y.1⁻¹ * y.1
        rw [inv_mul_cancel_right]
      · show z = z / y.2 * y.2
        rw [div_mul_cancel₀ _ hy0]
    rw [e, Multiset.count_map_eq_count' _ _ hinj, Multiset.coe_count]
    congr!
  rw [this]
  rw [Nat.cast_list_sum, List.map_map]
  rfl

end GeneralLinearForms.Proofs₂.ProductListMultiplicities
