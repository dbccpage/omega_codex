import Mathlib

namespace PadicSections
namespace G

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def reducedMonomialSpan (p n : ℕ) (c : Fin n → S) : Submodule k S :=
  Submodule.span k (Set.range fun e : Fin n → Fin p => ∏ i, c i ^ (e i : ℕ))

theorem prod_pow_pi_single {n : ℕ} (c : Fin n → S) (i : Fin n) (m : ℕ) :
    (∏ l, c l ^ (Pi.single i m : Fin n → ℕ) l) = c i ^ m := by
  rw [Fintype.prod_eq_single i (fun l hl => by simp [hl])]
  simp

theorem monomial_mem_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) (hp : 2 ≤ p)
    (hc : ∀ j, c j ^ p ∈ Submodule.span k (Set.range c)) :
    ∀ e : Fin n → ℕ, (∏ i, c i ^ e i) ∈ reducedMonomialSpan (k := k) p n c := by
  suffices h : ∀ d, ∀ e : Fin n → ℕ, ∑ i, e i = d →
      (∏ i, c i ^ e i) ∈ reducedMonomialSpan (k := k) p n c by
    intro e; exact h _ e rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro e he
    by_cases hall : ∀ i, e i < p
    · exact Submodule.subset_span ⟨fun i => ⟨e i, hall i⟩, rfl⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hc j)
      set e' : Fin n → ℕ := Function.update e j (e j - p) with he'
      have hj' : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
      have hsplit : (∏ i, c i ^ e i) = (∏ i, c i ^ e' i) * c j ^ p := by
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hj' (fun i => c i ^ e i),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hj' (fun i => c i ^ e' i)]
        have hr : (∏ i ∈ Finset.univ \ {j}, c i ^ e' i) = ∏ i ∈ Finset.univ \ {j}, c i ^ e i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := by simpa using hi
          simp [he', Function.update_of_ne hij]
        rw [hr]
        simp only [he', Function.update_self]
        rw [mul_comm (c j ^ (e j - p)), mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_comm]
      rw [hsplit, ← ha, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      have h1 : ∑ l, e' l = (e j - p) + ∑ l ∈ Finset.univ \ {j}, e l :=
        Finset.sum_update_of_mem hj' _ _
      have h2 : ∑ l, e l = e j + ∑ l ∈ Finset.univ \ {j}, e l :=
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj' _
      set ee : Fin n → ℕ := e' + Pi.single i 1 with hee
      have h3 : ∑ l, ee l = ∑ l, e' l + 1 := by
        simp [hee, Pi.add_apply, Finset.sum_add_distrib]
      have hlt : ∑ l, ee l < d := by omega
      have := ih _ hlt ee rfl
      have hm : (∏ l, c l ^ ee l) = (∏ l, c l ^ e' l) * c i := by
        simp only [hee, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_pi_single, pow_one]
      rwa [hm] at this

end G
end PadicSections
