import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeStatements

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem exists_pivots_of_submodule {K U : Type} [Field K] [AddCommGroup U] [Module K U] {r : ℕ}
    (b : Module.Basis (Fin r) K U) :
    ∀ (n : ℕ) (S : Submodule K U), Module.finrank K S = n →
      ∃ (P : Finset (Fin r)) (w : Fin r → U), (∀ q ∈ P, w q ∈ S) ∧
        ∀ y ∈ S, y = ∑ q ∈ P, b.coord q y • w q := by
  haveI : FiniteDimensional K U := Module.Finite.of_basis b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  by_cases hbot : S = ⊥
  · refine ⟨∅, fun _ => 0, by simp, fun y hy => ?_⟩
    rw [hbot, Submodule.mem_bot] at hy
    simp [hy]
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨p, hp⟩ : ∃ p, b.coord p x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx0 (b.ext_elem fun i => by simpa using h i)
  set w₀ := (b.coord p x)⁻¹ • x with hw₀
  have hw₀S : w₀ ∈ S := S.smul_mem _ hxS
  have hw₀p : b.coord p w₀ = 1 := by rw [hw₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hp]
  set S₁ := S ⊓ LinearMap.ker (b.coord p) with hS₁
  have hlt : S₁ < S := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : x ∈ S₁ := h ▸ hxS
    exact hp (LinearMap.mem_ker.1 this.2)
  have hrk : Module.finrank K S₁ < n := hS ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨P₁, w₁, hw₁S, hw₁⟩ := ih _ hrk S₁ rfl
  set P₁' := P₁.erase p
  have hw₁' : ∀ y ∈ S₁, y = ∑ q ∈ P₁', b.coord q y • w₁ q := by
    intro y hy
    rw [Finset.sum_erase]
    · exact hw₁ y hy
    · rw [LinearMap.mem_ker.1 hy.2, zero_smul]
  set w' := w₀ - ∑ q ∈ P₁', b.coord q w₀ • w₁ q
  refine ⟨insert p P₁', fun q => if q = p then w' else w₁ q, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · dsimp only
      rw [if_pos rfl]
      exact S.sub_mem hw₀S (S.sum_mem fun q hq => S.smul_mem _ (hw₁S q (Finset.mem_of_mem_erase hq)).1)
    · dsimp only
      rw [if_neg (Finset.ne_of_mem_erase hq)]
      exact (hw₁S q (Finset.mem_of_mem_erase hq)).1
  · intro y hy
    rw [Finset.sum_insert (Finset.notMem_erase p P₁)]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ q ∈ P₁', b.coord q y • (if q = p then w' else w₁ q) =
        ∑ q ∈ P₁', b.coord q y • w₁ q :=
      Finset.sum_congr rfl fun q hq => by rw [if_neg (Finset.ne_of_mem_erase hq)]
    rw [hsum]
    have hy1 : y - b.coord p y • w₀ ∈ S₁ := by
      refine ⟨S.sub_mem hy (S.smul_mem _ hw₀S), ?_⟩
      show b.coord p (y - b.coord p y • w₀) = 0
      rw [map_sub, map_smul, hw₀p, smul_eq_mul, mul_one, sub_self]
    have e := hw₁' _ hy1
    simp only [map_sub, map_smul, smul_eq_mul, sub_smul, mul_smul, Finset.sum_sub_distrib] at e
    rw [← Finset.smul_sum] at e
    have e2 : y = b.coord p y • w₀ + (∑ q ∈ P₁', b.coord q y • w₁ q -
        b.coord p y • ∑ q ∈ P₁', b.coord q w₀ • w₁ q) := by
      rw [← e]; abel
    refine e2.trans ?_
    simp only [w', smul_sub]
    abel

theorem GrdNineCLatMid_holds : SubspacePivotGenerators := by
  intro K V _ _ _ O T r v hv
  let U := Submodule.span K (Set.range v)
  let b : Module.Basis (Fin r) K U := Module.Basis.span hv
  obtain ⟨P, w, hwS, hw⟩ := exists_pivots_of_submodule b _ (T.comap U.subtype) rfl
  refine ⟨r, fun l => if l ∈ P then (w l : V) else 0, fun l => ?_, fun c hc => ⟨c, ?_⟩⟩
  · dsimp only
    split_ifs with h
    · exact hwS l h
    · exact T.zero_mem
  · set x : U := ∑ l, (c l : K) • b l with hx
    have hxv : (x : V) = ∑ l, (c l : K) • v l := by
      rw [hx, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Submodule.coe_smul, Module.Basis.span_apply]
    have hxT : x ∈ T.comap U.subtype := by
      show (x : V) ∈ T
      rw [hxv]; exact hc
    have hco : ∀ q, b.coord q x = (c q : K) := by
      intro q
      rw [hx, map_sum]
      simp [Finsupp.single_apply]
    have e := congrArg Subtype.val (hw x hxT)
    rw [← hxv, e]
    simp only [hco, Submodule.coe_sum, Submodule.coe_smul]
    simp only [smul_ite, smul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

end G
end PadicSections
