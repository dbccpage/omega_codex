import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_fun_atEveryPrime (h0 : GraphOfGroupsFunctorialityAtEveryPrime p) : TreeFunctorialityAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x Γ' E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' Θ φ u hH hH' hG hN hG' hN' hΘ h hM
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hφ := as_cont Θ φ hΘ h
  have hs := as_symm_cont φ hφ
  refine h0 hp _ g n α β x _ g' α' β' x' k k' G G' φ u hH.2.2.2.1 hH.2.2.2.2.1 hH'.2.2.2.2.1 hG hG' hφ hM
    (fun e => as_node Θ φ hφ h hM hN hN' e (hG.2.1.1 e).1 (hG.2.1.1 e).2) fun e' => ?_
  obtain ⟨e, he⟩ := as_node Θ.symm φ.symm hs (fun y => Θ.injective (by
    rw [← h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])) (as_mk_symm hφ hM) hN' hN e'
    (hG'.2.1.1 e').1 (hG'.2.1.1 e').2
  refine ⟨e, conjCyc_symm₂ ?_⟩
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ he

theorem exists_graphIso_natural_conjNormal_atEveryPrime (h0 : TreeFunctorialityAtEveryPrime p) (hp : 2 ≤ p) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (e : E) :
    ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I := by
  refine h0 hp Γ E π g n α β x Γ E π g α β x k k G G (MulAut.conj e) (MulAut.conjNormal e)
    (padicCyclotomicChar (π e : padicAbsGaloisGroup p)) hH hH hG hN hG hN
    ((continuous_const.mul continuous_id).mul continuous_const) (fun y => rfl) fun j => ?_
  obtain ⟨u, hu, hu1, h⟩ := hH.2.2.2.2.2.1 j
  obtain ⟨t, ht⟩ := h e
  refine ⟨t, u, hu, hu1, ?_⟩
  have : MulAut.conjNormal e (x j) = _ := Subtype.ext ht
  rw [this]
  group

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
