import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_range_algebraMap_of_isIntegral {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {x : K}
    (hx : IsIntegral k x) : x ∈ Set.range (algebraMap k K) :=
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))

theorem exists_map_eq_of_isIntegralElem {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (p : K[X])
    (hp : (mapRingHom (algebraMap k K)).IsIntegralElem p) :
    ∃ q : k[X], q.map (algebraMap k K) = p := by
  classical
  let _ : Algebra k[X] K[X] := (mapRingHom (algebraMap k K)).toAlgebra
  have hp' : IsIntegral k[X] p := hp
  have hval : ∀ c : k, ∃ b : k, algebraMap k K b = p.eval (algebraMap k K c) := by
    intro c
    have h := IsIntegral.map_of_comp_eq (evalRingHom c) (evalRingHom (algebraMap k K c))
      (by
        ext q
        · simp [RingHom.algebraMap_toAlgebra]
        · simp [RingHom.algebraMap_toAlgebra]) hp'
    exact mem_range_algebraMap_of_isIntegral h
  choose v hv using hval
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (p.natDegree + 1)
  let q : k[X] := Lagrange.interpolate s id v
  refine ⟨q, ?_⟩
  have hinj : Function.Injective (algebraMap k K) := (algebraMap k K).injective
  let s' : Finset K := s.map ⟨algebraMap k K, hinj⟩
  symm
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s'
  · have hq : (q.map (algebraMap k K)).degree < s'.card := by
      rw [Polynomial.degree_map]
      simp only [s', Finset.card_map]
      exact (Lagrange.degree_interpolate_lt (s := s) (v := (id : k → k)) (r := v) (Set.injOn_id _))
    have hp2 : p.degree < s'.card := by
      simp only [s', Finset.card_map, hs]
      calc p.degree ≤ p.natDegree := Polynomial.degree_le_natDegree
        _ < _ := by exact_mod_cast Nat.lt_succ_self _
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hp2 hq)
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
    rw [Polynomial.eval_map_algebraMap]
    change _ = aeval (algebraMap k K c) q
    rw [Polynomial.aeval_algebraMap_apply]
    have := Lagrange.eval_interpolate_at_node (s := s) (v := (id : k → k)) (r := v) (Set.injOn_id _) hc
    simp only [id] at this
    change _ = algebraMap k K (Polynomial.eval c q)
    rw [this, hv]
    rfl

end G
end PadicSections
