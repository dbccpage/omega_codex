import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.GeneratorBoundStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.BaseLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.TopologicalGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace GeneratorCountBoundProof

open B FrattiniFrame FrattiniQuotientBounds GeneratorCountBound

theorem pad_dense {G : Type} [Group G] [TopologicalSpace G] {d n : ℕ} (hdn : d ≤ n)
    (y : Fin d → G) (hy : Dense ((Subgroup.closure (Set.range y) : Subgroup G) : Set G)) :
    ∃ x : Fin n → G, Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) := by
  refine ⟨fun i => if h : i.val < d then y ⟨i.val, h⟩ else 1, hy.mono ?_⟩
  apply Subgroup.closure_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.2 hdn⟩, ?_⟩
  simp [j.2]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem genBd_of : TopologicalGeneratorBound := by
  intro p g l t k L A _ _ _ _ _ T hT
  obtain ⟨hk, -, -, hCI, hl, hl0, hF, hG, hA, halg, hTf, hTt⟩ := hT
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  obtain ⟨-, hc, ht, hp⟩ := galois_towerGroup_isProL k L A l T hB
  have := hc
  have := ht
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hl0
  let _ := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l T))
  obtain ⟨hFH, hfin, hcard, hgen⟩ := topLayer_genus_and_places (A := A) (l := l) T hk hF hTf
  have hd := rank_eq_two_mul_genus_add_card_sub_one towerKummerTheory_holds hB z hz (⊤ : Subgroup (towerGaloisGroup₂ k L A l T))
    (by simp) hCI hfin g hFH (hgen (g : ℤ) hG)
  obtain ⟨y, hy⟩ := cgTopGen_holds l (towerGaloisGroup₂ k L A l T) _ hl hp hd
  refine pad_dense ?_ y hy
  rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
  omega

end GeneratorCountBoundProof
end G
end PadicSections
