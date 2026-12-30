import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivalenceStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups MkIso)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl IsContinuousIsoOver)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ}
theorem isClosedSurfaceGroupExtension_of_hypB {g : ℕ} {α β : Fin g → π.ker} (h : IsClosedSurfaceGroupExtension₂ p π α β) : IsClosedSurfaceGroupExtension p π α β (nl π.ker) :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, by have := h.2.2.2.1; omega, h.2.2.2.2⟩
theorem nod_of_leglessNodalConclusion {g k : ℕ} {G : CuspidalGraphOfGroups π.ker k 0} (h : LeglessNodalConclusion p π g G) : Nod p π (nl π.ker) g G :=
  ⟨h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.1⟩, h.2.2.2.2⟩
omit [IsTopologicalGroup E] [IsTopologicalGroup E'] in
theorem as_iso {Θ : E ≃* E'} : MkIso π π' (nl π.ker) (nl π'.ker) Θ ↔ IsContinuousIsoOver π π' Θ :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun j => j.elim0⟩⟩
end

theorem as_fun (h : FunAuxiliaryStatement p) : ClosedTreeFunctoriality p := by
  intro hp Γ E _ _ _ _ _ _ π g α β Γ' E' _ _ _ _ _ _ π' g' α' β' k k' G G' Θ φ a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨u, I, -, h1⟩ := h hp Γ E π g 0 α β _ Γ' E' π' g' α' β' _ k k' G G' Θ φ (isClosedSurfaceGroupExtension_of_hypB a1) (isClosedSurfaceGroupExtension_of_hypB a2) (nod_of_leglessNodalConclusion a3) a4
    (nod_of_leglessNodalConclusion a5) a6 a7 a8
  exact ⟨u, I, h1⟩

theorem as_glue (h : ActionOnUnionOfTowers p) : ClosedActionOnUnionOfTowers p := fun hp Γ E _ _ _ _ _ _ π g α β k G ε C c a1 a2 =>
  h hp Γ E π g 0 α β _ k G ε C c (isClosedSurfaceGroupExtension_of_hypB a1) (nod_of_leglessNodalConclusion a2)

theorem as_T (h : EdgeThicknessClassStatement p) : ThirdAuxiliaryStatement p := fun hp Γ E _ _ _ _ _ _ π g α β k G ε C c a1 a2 =>
  h hp Γ E π g 0 α β _ k G ε C c (isClosedSurfaceGroupExtension_of_hypB a1) (nod_of_leglessNodalConclusion a2)

theorem as_act (h : ActionOnCurveDatum p) : ClosedActionOnDatum p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ε C c a1 a2 a3 a4 s
  exact (h hp Γ E π g 0 α β _ k G ε C c (isClosedSurfaceGroupExtension_of_hypB a1) (nod_of_leglessNodalConclusion a2) a3 a4 s).imp fun u h1 => h1.imp fun I h2 =>
    h2.imp fun A h3 => h3.2

theorem closedNodalIsomorphismsFixedGraph_of_nodalIsomTheorem (h : NodalIsomTheoremFixedGraph p) : ClosedNodalIsomorphismsFixedGraph p := by
  intro hp Γ E _ _ _ _ _ _ π g α β E' _ _ _ _ _ _ π' g' α' β' k k' G G' ε C C' c c' a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2
  simpa only [as_iso] using h hp Γ E π g 0 α β _ E' π' g' α' β' _ k k' G G' ε C C' c c' (isClosedSurfaceGroupExtension_of_hypB a1) (isClosedSurfaceGroupExtension_of_hypB a2)
    (nod_of_leglessNodalConclusion a3) a4 (nod_of_leglessNodalConclusion a5) a6 a7 a8 a9 b1 b2

theorem closedNodalIsomorphisms_of_nodalIsomTheorem (h : NodalIsomTheorem p) : ClosedNodalIsomorphisms p := by
  intro hp Γ E _ _ _ _ _ _ π g α β E' _ _ _ _ _ _ π' g' α' β' k k' G G' ε C C' c c' a1 a2 a3 a4 a5 a6 a7 a8 a9
  simpa only [as_iso] using h hp Γ E π g 0 α β _ E' π' g' α' β' _ k k' G G' ε C C' c c' (isClosedSurfaceGroupExtension_of_hypB a1) (isClosedSurfaceGroupExtension_of_hypB a2)
    (nod_of_leglessNodalConclusion a3) a4 (nod_of_leglessNodalConclusion a5) a6 a7 a8 a9

theorem as_iff (h : ClosedNodalTheorem p) (hB : ClosedNodalConverse p) : ClosedTheoremAsEquivalence p := fun hp Γ E _ _ _ _ _ _ π g α β a =>
  ⟨h hp Γ E π g α β, fun ⟨k, G, b⟩ => (hB hp Γ E π g α β k G a b).1⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
