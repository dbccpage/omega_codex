import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.FiniteSupportVanishing

open Polynomial

namespace GeneralLinearForms.Proofs₂.ComplexPlaceBalance

theorem exS (I : Type) (s : Finset I) (f : I → ℕ) (A : I → Multiset ℂ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ S : Finset ℂ, ∀ i ∈ s, ∀ z : ℂ, z ^ f i ∈ A i → z ∈ S := by
  classical
  refine ⟨s.biUnion fun i => (A i).toFinset.biUnion fun a => (nthRoots (f i) a).toFinset, fun i hi z hz => ?_⟩
  simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
  exact ⟨i, hi, _, hz, (mem_nthRoots (hf i hi)).2 rfl⟩

theorem main : GeneralLinearForms.ComplexPlaces.SignedRootCountBalance := by
  classical
  intro I J s t Q f f' A P A' hQ hs ht h
  obtain ⟨S1, hS1⟩ := exS I s f A (fun i hi => (hs i hi).1)
  obtain ⟨S2, hS2⟩ := exS J t f' A' (fun j hj => (ht j hj).1)
  set G : ℂ → ℤ := fun z => ∑ i ∈ s, ((A i).count (z ^ f i) : ℤ) - ∑ j ∈ t, ((A' j).count (z ^ f' j) : ℤ) with hG
  have key : ∀ z : ℂ, z ≠ 0 → G z - G (z / Q) = ∑ i ∈ s, ((P i).count (z ^ f i) : ℤ) := by
    intro z hz
    have := h z hz
    simp only [Finset.sum_sub_distrib, Complex.ofReal_pow, ← div_pow] at this
    simp only [hG]
    linarith
  have hsupp : ∀ z, G z ≠ 0 → z ∈ S1 ∪ S2 := by
    intro z hz
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    apply hz
    have a1 : ∑ i ∈ s, ((A i).count (z ^ f i) : ℤ) = 0 := Finset.sum_eq_zero fun i hi => by
      have : z ^ f i ∉ A i := fun hm => hn.1 (hS1 i hi z hm)
      simp [Multiset.count_eq_zero_of_notMem this]
    have a2 : ∑ j ∈ t, ((A' j).count (z ^ f' j) : ℤ) = 0 := Finset.sum_eq_zero fun j hj => by
      have : z ^ f' j ∉ A' j := fun hm => hn.2 (hS2 j hj z hm)
      simp [Multiset.count_eq_zero_of_notMem this]
    simp only [hG, a1, a2, sub_zero]
  have hG0 : ∀ z : ℂ, z ≠ 0 → G z = 0 := eq_zero_of_finite_support_of_div_le G (S1 ∪ S2) hsupp Q hQ (fun z hz => by
    have := key z hz
    have hp : (0 : ℤ) ≤ ∑ i ∈ s, ((P i).count (z ^ f i) : ℤ) := Finset.sum_nonneg fun i _ => by positivity
    linarith)
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  have c2 : ∀ z : ℂ, z ≠ 0 → ∑ i ∈ s, (A i).count (z ^ f i) = ∑ j ∈ t, (A' j).count (z ^ f' j) := by
    intro z hz
    have := hG0 z hz
    simp only [hG] at this
    have h3 : ((∑ i ∈ s, (A i).count (z ^ f i) : ℕ) : ℤ) = ((∑ j ∈ t, (A' j).count (z ^ f' j) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h3
  refine ⟨?_, c2, ?_⟩
  · intro i hi
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have ha0 : a ≠ 0 := fun e => (hs i hi).2.2 (e ▸ ha)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a (hs i hi).1
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (hs i hi).1.ne'] at hz
      exact ha0 hz.symm
    have k := key z hz0
    rw [hG0 z hz0, hG0 (z / Q) (div_ne_zero hz0 hQ0), sub_zero] at k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 k.symm i hi
    rw [hz] at this
    have h4 : 0 < (P i).count a := Multiset.count_pos.2 ha
    omega
  · have e1 : ∀ i ∈ s, ∑ z ∈ S1 ∪ S2, (A i).count (z ^ f i) = f i * (A i).card := fun i hi =>
      sum_count (f i) (hs i hi).1 _ (A i) (hs i hi).2.1 (fun z hz => Finset.mem_union_left _ (hS1 i hi z hz))
    have e2 : ∀ j ∈ t, ∑ z ∈ S1 ∪ S2, (A' j).count (z ^ f' j) = f' j * (A' j).card := fun j hj =>
      sum_count (f' j) (ht j hj).1 _ (A' j) (ht j hj).2 (fun z hz => Finset.mem_union_right _ (hS2 j hj z hz))
    rw [← Finset.sum_congr rfl e1, ← Finset.sum_congr rfl e2, Finset.sum_comm, Finset.sum_comm (s := t)]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z = 0
    · subst hz
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j hj
        rw [zero_pow (ht j hj).1.ne']; exact Multiset.count_eq_zero_of_notMem (ht j hj).2
      · intro i hi
        rw [zero_pow (hs i hi).1.ne']; exact Multiset.count_eq_zero_of_notMem (hs i hi).2.1
    · exact c2 z hz

end GeneralLinearForms.Proofs₂.ComplexPlaceBalance
