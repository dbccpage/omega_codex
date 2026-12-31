import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem functionAlgebraImplication1_holds : galoisTopologyStatement8 := by
  intro hV0 S hS
  have : Finite S := hS.to_subtype
  let c : Unit → C(Lf S, ℂ) := fun _ => ⟨fun z => z.1, continuous_subtype_val⟩
  let D : S → MvPolynomial Unit ℂ := fun s => MvPolynomial.X () - MvPolynomial.C s.1
  refine hV0 (Lf S) Unit S c D (LineFunctionAlgebra S) ?_ ?_ ?_
  · refine Topology.IsEmbedding.of_comp (g := fun v : Unit → ℂ => v ())
      (by fun_prop) (continuous_apply ()) ?_
    exact Topology.IsEmbedding.subtypeVal
  · ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, D, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, c]
    constructor
    · rintro ⟨x, rfl⟩ j h
      exact x.2 (by have h' : x.1 = j.1 := sub_eq_zero.mp h; rw [h']; exact j.2)
    · intro h
      refine ⟨⟨v (), fun hv => h ⟨v (), hv⟩ (sub_self _)⟩, ?_⟩
      funext i
      rfl
  · unfold LineFunctionAlgebra
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, D, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, c]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact Or.inl ⟨(), ContinuousMap.ext h⟩
      · exact Or.inr ⟨⟨s, hs⟩, h⟩
    · rintro (⟨i, rfl⟩ | ⟨⟨s, hs⟩, h⟩)
      · exact Or.inl fun z => rfl
      · exact Or.inr ⟨s, hs, h⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
