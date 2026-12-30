import Mathlib

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section

theorem prod_map_eq_zero_of_finrank_lt_length {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Ring A] [Algebra K A]
    (f : V →ₗ[K] A) (hf : ∀ v, f v * f v = 0) (W : Submodule K V) [FiniteDimensional K W]
    (L : List V) (hL : ∀ v ∈ L, v ∈ W) (hlen : Module.finrank K W < L.length) :
    (L.map f).prod = 0 := by
  set F : ExteriorAlgebra K V →ₐ[K] A := ExteriorAlgebra.lift K ⟨f, hf⟩ with hFdef
  have hF : (L.map f).prod = F (ExteriorAlgebra.ιMulti K L.length L.get) := by
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn ?_)
    funext i
    simp [hFdef, ExteriorAlgebra.lift_ι_apply]
  rw [hF]
  have hdep : ¬ LinearIndependent K L.get := by
    intro hli
    let v' : Fin L.length → W := fun i => ⟨L.get i, hL _ (List.get_mem L i)⟩
    have hli' : LinearIndependent K v' := LinearIndependent.of_comp W.subtype hli
    have h2 := hli'.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h2
    omega
  rw [AlternatingMap.map_linearDependent _ _ hdep, map_zero]

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
