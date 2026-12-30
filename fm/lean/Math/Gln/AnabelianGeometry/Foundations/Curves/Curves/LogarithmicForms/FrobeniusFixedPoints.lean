import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace FrobeniusFixedPrimeField

open Polynomial

theorem prime_fixed {k : Type} [Field k] {q : ℕ} (hq : q.Prime) [CharP k q] (x : k)
    (hx : x ^ q = x) : ∃ n : ℤ, x = n := by
  classical
  have := Fact.mk hq
  by_contra H
  push Not at H
  set P : k[X] := X ^ q - X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hq.one_lt
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq k hq.one_lt
  have hroot : ∀ y : k, y ^ q = y → y ∈ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP]
    simp [hy]
  have hcast : ∀ j : ℕ, ((j : k)) ^ q = j := by
    intro j
    have := map_natCast (frobenius k q) j
    rwa [frobenius_def] at this
  set Z : Finset k := insert x ((Finset.range q).image (fun j : ℕ => (j : k))) with hZ
  have hxZ : x ∉ (Finset.range q).image (fun j : ℕ => (j : k)) := by
    intro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    exact H j (by rw [Int.cast_natCast]; exact hj.symm)
  have hinj : Set.InjOn (fun j : ℕ => (j : k)) (Finset.range q) := by
    intro i hi j hj hij
    have h := (CharP.natCast_eq_natCast k q).mp hij
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h
  have hcard : Z.card = q + 1 := by
    rw [hZ, Finset.card_insert_of_notMem hxZ, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : Z ⊆ P.roots.toFinset := by
    intro y hy
    rw [hZ, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hroot y hx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hroot _ (hcast j)
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le P.roots
  have h3 := card_roots' P
  omega

theorem bij {k W : Type} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {q : ℕ} (hq : q.Prime) (ψ : W →+ W) (hinj : Function.Injective ψ)
    (hs : ∀ (c : k) (w : W), ψ (c ^ q • w) = c • ψ w) : Function.Bijective ψ := by
  refine ⟨hinj, ?_⟩
  let b := Module.finBasis k W
  have hli : LinearIndependent k (fun i => ψ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ψ (∑ j, g j ^ q • b j) = 0 := by
      rw [map_sum]
      simpa only [hs] using hg
    have h2 : ∑ j, g j ^ q • b j = 0 := hinj (by rw [h1, map_zero])
    have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => g j ^ q) h2 i
    exact pow_eq_zero_iff hq.ne_zero |>.mp h3
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  intro w
  have hw : w ∈ Submodule.span k (Set.range fun i => ψ (b i)) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hw
  refine ⟨∑ i, c i ^ q • b i, ?_⟩
  rw [map_sum, ← hc]
  simp only [hs]

end FrobeniusFixedPrimeField
end K
end PadicSections
