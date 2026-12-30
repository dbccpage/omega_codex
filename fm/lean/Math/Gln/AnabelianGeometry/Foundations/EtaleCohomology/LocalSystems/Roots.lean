import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.CoefficientVanishing
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
theorem localSystem_roots_holds : Rts := by
  intro K _ _ A B hA hB
  set s := (A + B).toFinset with hs
  have s0 : ∀ x ∈ s, x ≠ 0 := by
    rintro x hx rfl
    simp [hs, hA, hB] at hx
  refine ⟨fun h => ?_, fun n₀ h => ?_⟩
  · obtain ⟨e, ⟨he, h⟩, hn⟩ := h.exists_notMem_finset ((s ×ˢ s).image fun q => orderOf (q.1 / q.2))
    have hi : Set.InjOn (· ^ e) (s : Set K) := by
      intro x hx y hy (hxy : x ^ e = y ^ e)
      by_contra c
      haveI := Fact.mk he
      refine hn (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, orderOf_eq_prime ?_ ?_⟩)
      · rw [div_pow, hxy, div_self (pow_ne_zero _ (s0 y hy))]
      · exact fun e => c ((div_eq_one_iff_eq (s0 y hy)).1 e)
    have := congrArg (Multiset.map (Function.invFunOn (· ^ e) (s : Set K))) h
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_congr (g := id) rfl, Multiset.map_congr (s := B) (g := id) rfl] at this
    · simpa using this
    · exact fun x hx => hi.leftInvOn_invFunOn (by simp [hs, hx])
    · exact fun x hx => hi.leftInvOn_invFunOn (by simp [hs, hx])
  · have e : ∀ (M : Multiset K) (n : ℕ), M.toFinset ⊆ s → (M.map (· ^ n)).sum = ∑ x ∈ s, (M.count x : K) * x ^ n := by
      intro M n hM
      rw [Finset.sum_multiset_map_count, Finset.sum_subset hM]
      · simp
      · intro x _ hx
        rw [Multiset.count_eq_zero.2 (by simpa using hx), zero_smul]
    ext x
    by_cases hx : x ∈ s
    · have := e1_one s (fun y => ((A.count y : K) - B.count y) * y ^ n₀) id (fun n _ => by
        have := h (n₀ + n) (by omega)
        rw [e A _ (by simp [hs]), e B _ (by simp [hs]), ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        rw [← this]
        exact Finset.sum_congr rfl fun y _ => by simp only [id]; ring) x hx fun k _ e => e
      have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (s0 x hx))
      exact_mod_cast sub_eq_zero.1 this
    · simp only [hs, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hx
      rw [Multiset.count_eq_zero.2 hx.1, Multiset.count_eq_zero.2 hx.2]
end PadicSections.G.FunctionFieldLanglands
