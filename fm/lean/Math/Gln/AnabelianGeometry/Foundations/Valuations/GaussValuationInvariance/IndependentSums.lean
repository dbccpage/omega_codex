import Mathlib

namespace PadicSections
namespace G

def HasIndependentSumRep (k L A F : Type) [Field k] [Field L] [Field A] [Field F] [Algebra k L]
    [Algebra A F] [Algebra L F] (p : F) : Prop :=
  ∃ (n : ℕ) (c : Fin n → A) (b : Fin n → L), LinearIndependent k b ∧
    p = ∑ i, algebraMap A F (c i) * algebraMap L F (b i)

theorem hasIndependentSumRep_sum {k L A F : Type} [Field k] [Field L] [Field A] [Field F] [Algebra k L]
    [Algebra k A] [Algebra A F] [Algebra L F]
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    {n : ℕ} (a : Fin n → A) (ℓ : Fin n → L) :
    HasIndependentSumRep k L A F (∑ i, algebraMap A F (a i) * algebraMap L F (ℓ i)) := by
  set W := Submodule.span k (Set.range ℓ) with hW
  haveI : Module.Finite k W := FiniteDimensional.span_of_finite k (Set.finite_range ℓ)
  let e := Module.finBasis k W
  have hmem : ∀ i, ℓ i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let d : Fin n → Fin (Module.finrank k W) → k := fun i j => e.repr ⟨ℓ i, hmem i⟩ j
  have hℓ : ∀ i, ℓ i = ∑ j, d i j • (e j : L) := by
    intro i
    have h := e.sum_repr ⟨ℓ i, hmem i⟩
    have h2 := congrArg (fun w : W => (w : L)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  refine ⟨Module.finrank k W, fun j => ∑ i, a i * algebraMap k A (d i j), fun j => (e j : L),
    e.linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  have h3 : ∀ i, algebraMap L F (ℓ i) =
      ∑ j, algebraMap A F (algebraMap k A (d i j)) * algebraMap L F (e j : L) := by
    intro i
    rw [hℓ i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, hk]
  simp only [h3, Finset.mul_sum, map_sum, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem exists_eq_div_hasIndependentSumRep {k L A F : Type} [Field k] [Field L] [Field A] [Field F] [Algebra k L]
    [Algebra k A] [Algebra A F] [Algebra L F]
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤) (x : F) :
    ∃ p q : F, HasIndependentSumRep k L A F p ∧ HasIndependentSumRep k L A F q ∧ q ≠ 0 ∧ x = p / q := by
  have hspan : ∀ y ∈ Algebra.adjoin A (Set.range (algebraMap L F)), HasIndependentSumRep k L A F y := by
    intro y hy
    have hy' : y ∈ Submodule.span A (Set.range (algebraMap L F)) := by
      have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin A (Set.range (algebraMap L F))) := hy
      rw [Algebra.adjoin_eq_span] at h1
      refine Submodule.span_mono ?_ h1
      intro z hz
      have hle : Submonoid.closure (Set.range (algebraMap L F)) ≤
          (algebraMap L F).rangeS.toSubmonoid := by
        rw [Submonoid.closure_le]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      obtain ⟨a, ha⟩ := hle hz
      exact ⟨a, ha⟩
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hy'
    choose ℓ hℓ using fun i => (g i).2
    have e : y = ∑ i, algebraMap A F (f i) * algebraMap L F (ℓ i) := by
      rw [← hfg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, hℓ i]
    rw [e]
    exact hasIndependentSumRep_sum hk f ℓ
  have hx : x ∈ IntermediateField.adjoin A (Set.range (algebraMap L F)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  have h1 : HasIndependentSumRep k L A F 1 := by
    have := hasIndependentSumRep_sum (k := k) hk (n := 1) (fun _ => (1 : A)) (fun _ => (1 : L))
    simpa using this
  by_cases hq0 : q = 0
  · refine ⟨0, 1, ?_, h1, one_ne_zero, by rw [hq0, div_zero, zero_div]⟩
    exact ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, by simp⟩
  · exact ⟨p, q, hspan p hp, hspan q hq, hq0, rfl⟩

end G
end PadicSections
