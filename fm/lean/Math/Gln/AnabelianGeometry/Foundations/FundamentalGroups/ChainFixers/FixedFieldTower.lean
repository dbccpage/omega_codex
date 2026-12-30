import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.OpenAndFree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.EulerCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B HR MoebiusChainField ChainFixerTower

namespace ChainFixerLayer

open RatFuncValuations RatFuncFinitePlaces RatFuncGenusZero RatFuncLinearPrimes

theorem three {k : Type} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option k) (ha : PtNorm a) :
    3 ≤ (ptS a).ncard := by
  have hfin := finite_cuspPlaces a
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hne : ∀ i j : Fin n, i ≠ j → pl (pointToPlace (a i)) ≠ pl (pointToPlace (a j)) := by
    intro i j hij h
    exact hij (ha.1 (pointToPlace_inj (projectiveLinePlace_inj h)))
  have h3 : ({pl (pointToPlace (a i0)), pl (pointToPlace (a i1)), pl (pointToPlace (a i2))} :
      Set (HPlace k (RatFunc k))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, hne i0 i1 (by simp [i0, i1, Fin.ext_iff]),
      hne i0 i2 (by simp [i0, i2, Fin.ext_iff]), hne i1 i2 (by simp [i1, i2, Fin.ext_iff]), rfl⟩
  have hsub : ({pl (pointToPlace (a i0)), pl (pointToPlace (a i1)), pl (pointToPlace (a i2))} :
      Set (HPlace k (RatFunc k))) ⊆ ptS a := by
    intro V hV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hV
    rcases hV with rfl | rfl | rfl <;> exact pointToPlace_mem_cusps a _
  have hle := Set.ncard_le_ncard hsub hfin
  rw [h3] at hle
  exact hle

end ChainFixerLayer

theorem chainFixerLayerHyp_holds : ChainFixerLayerHyp := by
  intro k _ p l n a hy i
  obtain ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ := hy
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  let _ := layerConstantAlgebra (ChainFixer l a i)
  have hB : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l := towerBase_ratFunc l hl hl0
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hS := towerHypothesis_cuspPlaces_of_ptNorm hn a ha
  have h3 := ChainFixerLayer.three hn a ha
  have hg0 : IsGenus k (RatFunc k) ((0 : ℕ) : ℤ) := by exact_mod_cast RatFuncGenusZero.isGenus
  obtain ⟨hF, hfinH, hcard, g, hg, -⟩ := layerGenusFormula_of_isOpen towerKummerTheory_holds kummerCoverHurwitzFormula_holds (ptS a) hB z hz
    hS.1 (by omega) 0 hg0 (ChainFixer l a i) (ChainFixerOpen.hc_open a i)
  refine ⟨⟨hfinH, fun g' hg' => ?_⟩, ?_⟩
  · have h0 := nonneg_of_isGenus hF hg'
    have : (3 : ℤ) ≤ ((layerPlaces₂ (ChainFixer l a i)).ncard : ℤ) := by exact_mod_cast h3.trans hcard
    omega
  · exact Set.nonempty_of_ncard_ne_zero (by omega)

end G
end PadicSections
