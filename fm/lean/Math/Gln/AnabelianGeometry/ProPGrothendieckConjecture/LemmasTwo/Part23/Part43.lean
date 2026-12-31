import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Filter Topology
theorem weightsFromCompletedLayers_of_weightAverages (le : DeepClosedLevels) (g1 : G1) (g2 : G2) (o1 : O1) (wp : WeightAverages) : WeightsFromCompletedLayers := by
  intro p _ P E _ _ _ _ _ _ j κ r ax g n S k m c w
  refine wp p P E j κ r ax fun O => ?_
  obtain ⟨Y, E', _, _, _, j', κ', r', f, a, b, l, t, u, v, h⟩ := le p P E j κ r ax g n S k m c w O
  have : j'.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, a.2.2.2.2.2.2.2.1 e q⟩⟩
  refine ⟨_, l, .comap this _, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, o1 p P E j κ r ax g n S Y E' j' κ' r' f a b t u (g2 p Y E' j' κ' r' a (g1 p Y E' j' κ' r' a v h))⟩
  have c : Tendsto (f.comp j) (𝓝 1) (𝓝 1) := map_one (f.comp j) ▸ (b.2.2.1.comp ax.2.2.1).tendsto 1
  exact (c.eventually a.2.2.2.2.2.2.2.2.1).mono fun x y => y ((DFunLike.congr_fun b.2.2.2.1 (j x)).trans (DFunLike.congr_fun ax.2.2.2.2.2.2.1 x))
end ProPGrothendieck.MotivicMarkedExtensions.W
