import Gln.ForMathlib.Elimination.Root.Basic
import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.Valuation.Place.Chevalley

open MvPolynomial Set

namespace Size

variable {ι : Type*} {σ : GrowthScale} {s : ℕ}

theorem HasSmallRelation.exists_forall_mem_smallRoots_erase {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq ι] {S : Set R} {x : ι → R} {U : Finset ι}
    (dep : HasSmallRelation (σ s) S fun i : U => x i)
    (hU : ∀ i, x i ∈ smallRoots (σ s) (S ∪ x '' U)) :
    ∃ j ∈ U, ∀ i, x i ∈ smallRoots (σ (s + 10)) (S ∪ x '' U.erase j) := by
  obtain ⟨⟨j, hj⟩, root⟩ := dep.exists_mem_smallRoots
  have root_j : x j ∈ smallRoots (σ s) (S ∪ x '' U.erase j) :=
    smallRoots_mono le_rfl (by grind) root
  exact ⟨j, hj, fun i ↦ mem_smallRoots_insert_trans
    (smallRoots_mono le_rfl (by grind) (hU i)) root_j⟩

theorem exists_comp_not_hasSmallRelation {R : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] (S : ℕ → Set R)
    (x : ι → R) (c : ℕ) (U : Set ι := univ)
    (hU : ∀ i, x i ∈ smallRoots (σ s)
      (S s ∪ x '' U) := by exact fun _ ↦ mem_smallRoots_of_mem (by simp))
    (mono : Monotone S := by exact monotone_const) :
    ∃ t ∈ Icc s (s + (c + 10) * Fintype.card ι), ∃ (d : ℕ) (T : Fin d ↪ ι), range T ⊆ U ∧
      (∀ i, x i ∈ smallRoots (σ t) (S t ∪ range (x ∘ T))) ∧
        ¬ HasSmallRelation (σ (t + c)) (S (t + c)) (x ∘ T) := by
  classical
  lift U to Finset ι using toFinite U
  have card := U.card_le_univ
  generalize Fintype.card ι = n at card
  induction U using Finset.strongInduction generalizing s n with | H U ih => ?_
  by_cases dep : HasSmallRelation (σ (s + c)) (S (s + c)) fun i : U => x i
  ·
    obtain ⟨j, hj, step :
        ∀ i, x i ∈ smallRoots (σ (s + c + 10)) (S (s + c + 10) ∪ x '' U.erase j)⟩ :=
      (dep.mono le_rfl (mono le_self_add)).exists_forall_mem_smallRoots_erase fun i ↦
        smallRoots_mono (σ.mono le_self_add) (union_subset_union_left _ (mono (by omega))) (hU i)
    obtain ⟨t, ⟨lower, upper⟩, d, T, subset, rest⟩ := ih _ (Finset.erase_ssubset hj) step _ le_rfl
    refine ⟨t, ⟨by omega, ?_⟩, d, T, subset.trans (U.erase_subset j), rest⟩
    grw [← card, ← Finset.card_erase_add_one hj, mul_add_one]
    omega
  ·
    let e := U.equivFin.symm
    let T := e.toEmbedding.trans (.subtype _)
    have range_eq : range T = U := (e.surjective.range_comp _).trans Subtype.range_coe
    exact ⟨s, ⟨le_rfl, le_self_add⟩, _, T, range_eq.le, by rwa [range_comp x, range_eq],
      mt (.of_comp · e.injective) dep⟩

end Size
