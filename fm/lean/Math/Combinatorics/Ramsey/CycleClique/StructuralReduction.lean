import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.Basic
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.CliqueBits
import combinatorics.ramsey.cycle_clique.CompactDecisions
import combinatorics.ramsey.cycle_clique.CompactLabels
import combinatorics.ramsey.cycle_clique.DenseCycles
import combinatorics.ramsey.cycle_clique.EdgeBits
import combinatorics.ramsey.cycle_clique.EdgeDecisions
import combinatorics.ramsey.cycle_clique.ExteriorFrames
import combinatorics.ramsey.cycle_clique.FiniteGraphs
import combinatorics.ramsey.cycle_clique.FrameProperties
import combinatorics.ramsey.cycle_clique.LabelDecisions
import combinatorics.ramsey.cycle_clique.LargeSystems
import combinatorics.ramsey.cycle_clique.MatrixBits
import combinatorics.ramsey.cycle_clique.OptimalSystems
import combinatorics.ramsey.cycle_clique.ThreeCycles

namespace OAI

namespace CycleClique
open scoped SimpleGraph

open scoped SimpleGraph

 
theorem Frame.exists_of_cliqueNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht : t ≤ G.cliqueNum) : Nonempty (Frame G t) := by
  obtain ⟨f⟩ := (complete_isContained_iff_le_cliqueNum G t).mpr ht
  exact ⟨⟨f.toEmbedding, fun i j hij => f.toHom.map_rel' (by simpa using hij)⟩⟩

 
theorem reduced_small_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k a : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 4) (ha : 2 ≤ a) (hak : a ≤ k)
    (horder : Fintype.card V = k*a+1) (hα : G.indepNum ≤ a)
    (hcycle : ¬ SimpleGraph.cycleGraph (k+1) ⊑ G)
    (hexp : ∀ I, G.IsIndepSet I → I.Nonempty →
      k*I.ncard+1 ≤ (closedNeighborhood G I).ncard) : False := by
  obtain ⟨hl,hu⟩ := counterexample_clique_bound hk ha hak horder hα hcycle hexp
  have hthree : 3 ≤ G.cliqueNum := (le_max_left _ _).trans hl
  obtain ⟨T⟩ := Frame.exists_of_cliqueNum hthree
  interval_cases k
  · exact (show ThreeHyp G a from ⟨horder,hα,hak,hcycle,hu,hexp⟩).contradiction T
  · have ho : Fintype.card V ≤ 17 := by omega
    by_cases hfour : 4 ≤ G.cliqueNum
    · obtain ⟨S⟩ := Frame.exists_of_cliqueNum hfour
      exact small_four_clique ho hcycle hexp S
    · exact (show FourHyp G from ⟨ho,hcycle,by omega,hexp⟩).contradiction T

 

theorem reduced_large_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k a : ℕ} (hk : 3 ≤ k) (ha : 2 ≤ a) (hak : a ≤ k)
    (horder : Fintype.card V = k*a+1) (hα : G.indepNum ≤ a)
    (hcycle : ¬ SimpleGraph.cycleGraph (k+1) ⊑ G)
    (hexp : ∀ I, G.IsIndepSet I → I.Nonempty →
      k*I.ncard+1 ≤ (closedNeighborhood G I).ncard)
    (hnine : 9 ≤ G.cliqueNum) : False := by
  classical
  obtain ⟨hl,hu⟩ := counterexample_clique_bound hk ha hak horder hα hcycle hexp
  obtain ⟨Q,hQ⟩ := G.exists_isNClique_cliqueNum
  have hc : (Q : Set V).ncard = G.cliqueNum := by
    rw [Set.ncard_coe_finset,hQ.card_eq]
  obtain ⟨P,hP⟩ := PathSystem.exists_optimal G (Q : Set V) (k:=k) (by omega)
  have hhalf : k/2 ≤ G.cliqueNum := (le_max_right _ _).trans hl
  have H : LargeSystem G (Q : Set V) k P :=
    ⟨hP,hQ.isClique,hcycle,by omega,by omega,by omega,by omega,hα.trans hak,hexp⟩
  exact H.contradiction

end CycleClique

end OAI
