import Mathlib

namespace PadicSections
namespace G
namespace FiniteOrbitIntegral

open Polynomial

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem iter_alg (σ : L →+* L) (ρ : Ω →+* Ω)
    (hρ : ∀ y, ρ (algebraMap L Ω y) = algebraMap L Ω (σ y)) (m : ℕ) (y : L) :
    (⇑ρ)^[m] (algebraMap L Ω y) = algebraMap L Ω ((⇑σ)^[m] y) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hρ, Function.iterate_succ_apply']

theorem orb_int (σ : L →+* L) (ρ : Ω →+* Ω)
    (hρ : ∀ y, ρ (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (horb : ∀ y : L, {z | ∃ m : ℕ, (⇑σ)^[m] y = z}.Finite) (x : Ω) (hx : IsIntegral L x) :
    {z | ∃ m : ℕ, (⇑ρ)^[m] x = z}.Finite := by
  set f := minpoly L x with hf
  have hf0 : f ≠ 0 := minpoly.ne_zero hx
  set n := f.natDegree
  let P : ℕ → L[X] := fun m => f.map (σ ^ m)
  let T : (Fin (n + 1) → L) → L[X] := fun w => ∑ i : Fin (n + 1), monomial (i : ℕ) (w i)
  have hPT : ∀ m, P m = T (fun i => (⇑σ)^[m] (f.coeff i)) := by
    intro m
    have hdeg : (P m).natDegree < n + 1 := by
      have := natDegree_map_le (f := σ ^ m) (p := f)
      change (f.map (σ ^ m)).natDegree < n + 1; omega
    rw [as_sum_range' (P m) (n + 1) hdeg]
    show _ = ∑ i : Fin (n + 1), (fun j : ℕ => monomial j ((⇑σ)^[m] (f.coeff j))) i
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => monomial j ((⇑σ)^[m] (f.coeff j))) (n + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [P, coeff_map, RingHom.coe_pow]
  have hW : {w : Fin (n + 1) → L | ∃ m : ℕ, (fun i : Fin (n + 1) => (⇑σ)^[m] (f.coeff i)) = w}.Finite := by
    refine (Set.Finite.pi (t := fun i : Fin (n + 1) => {z | ∃ m : ℕ, (⇑σ)^[m] (f.coeff i) = z})
      (fun i => horb _)).subset ?_
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, forall_const]
    exact fun i => ⟨m, rfl⟩
  have hPf : {Q : L[X] | ∃ m : ℕ, P m = Q}.Finite := by
    refine (hW.image T).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, (hPT m).symm⟩
  have hroot : ∀ m, (⇑ρ)^[m] x ∈ (P m).rootSet Ω := by
    intro m
    rw [mem_rootSet]
    refine ⟨(Polynomial.map_ne_zero_iff (σ ^ m).injective).2 hf0, ?_⟩
    have h0 : aeval x f = 0 := minpoly.aeval L x
    have := congrArg (⇑(ρ ^ m)) h0
    have heq : (ρ ^ m).comp (algebraMap L Ω) = (algebraMap L Ω).comp (σ ^ m) := by
      ext y
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_pow]
      exact iter_alg σ ρ hρ m y
    rw [map_zero, aeval_def, hom_eval₂, heq, RingHom.coe_pow] at this
    rw [aeval_def, eval₂_map]
    exact this
  refine ((hPf.biUnion fun Q _ => Q.rootSet_finite Ω)).subset ?_
  rintro _ ⟨m, rfl⟩
  exact Set.mem_biUnion ⟨m, rfl⟩ (hroot m)

end FiniteOrbitIntegral
end G
end PadicSections
