import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.HurwitzGeneratorsByDegree
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.UnramifiedStep
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.ChainLayers

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

theorem unramified_kummer_layer_chain_holds : UnramifiedKummerChainDegree := by
  intro p l hp hl hpl k₁ L M _ _ _ _ _ _ _ hLF N hN m y f hy hd hdeg i hi
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  haveI : NeZero (l : k₁) := ⟨hlk⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₁ l
  have hζ : IsPrimitiveRoot (algebraMap L M (algebraMap k₁ L ζ0)) l :=
    (hζ0.map_of_injective (algebraMap k₁ L).injective).map_of_injective (algebraMap L M).injective
  have hNle : ∀ j, N ≤ kummerLayer N y j := fun j => le_sup_left
  have hζK : ∀ j, algebraMap L M (algebraMap k₁ L ζ0) ∈ kummerLayer N y j := fun j =>
    hNle j (N.algebraMap_mem _)
  have hfK : ∀ j (hj : j < m), y ⟨j, hj⟩ ^ l ∈ kummerLayer N y j := fun j hj => by
    rw [hy]; exact hNle j (f _ : N).2
  have hd1 : ∀ j < m, (kummerLayer N y j).relfinrank (kummerLayer N y (j + 1)) = 1 ∨
      (kummerLayer N y j).relfinrank (kummerLayer N y (j + 1)) = l := fun j hj => by
    rw [kummerLayer_succ N y j hj]; exact relfinrank_adjoin_root_eq_one_or_prime hl _ hζ (hζK j) (hfK j hj)
  have htow := relfinrank_chain_eq_prod (kummerLayer N y) (kummerLayer_le_succ N y) m
  rw [kummerLayer_zero N y] at htow
  have hall := eq_of_prod_eq_pow_of_eq_one_or_eq hl.two_le
    (fun j => (kummerLayer N y j).relfinrank (kummerLayer N y (j + 1))) m hd1
    (htow.symm.trans hdeg)
  haveI := hN
  haveI := finiteDimensional_kummerLayer N hl.pos y (fun i => (f i : N)) hy i
  have hyE : y ⟨i, hi⟩ ∈ kummerLayer N y (i + 1) := by
    rw [kummerLayer_succ N y i hi]; exact subset_adjoin L _ (Or.inr rfl)
  exact kummer_root_chain_step hLF hl N (kummerLayer N y i) (kummerLayer N y (i + 1)) (hNle i)
    (kummerLayer_le_succ N y i) hyE (kummerLayer_succ N y i hi) hζ (hζK i) (f ⟨i, hi⟩) (hy _)
    (hd ⟨i, hi⟩) (hall i hi)

end G
end PadicSections
