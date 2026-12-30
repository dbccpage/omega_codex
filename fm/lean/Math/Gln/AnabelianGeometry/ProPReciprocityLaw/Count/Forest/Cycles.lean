import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Function

theorem exists_labels {Q X : Type} (T : Q → Q) (q : X → Q) {P : Set X} (hP : P.Finite)
    (hq : ∀ x ∈ P, q x ∈ periodicPts T) :
    ∃ V : Set (X × ℕ), V.Finite ∧ (∀ v ∈ V, v.1 ∈ P) ∧ V.InjOn (fun v => T^[v.2] (q v.1)) ∧
      ∀ x ∈ P, ∀ m ≤ minimalPeriod T (q x), ∀ k, ∃ s ≤ m, ∃ y ∈ P, ∃ i,
        T^[i] (q y) = T^[k + s] (q x) ∧ ∀ t < m, (y, i + t) ∈ V := by
  obtain ⟨C, hC, hb⟩ := Set.exists_subset_bijOn P fun x => periodicOrbit T (q x)
  refine ⟨{v | v.1 ∈ C ∧ v.2 < minimalPeriod T (q v.1)}, ?_, fun v hv => hC hv.1, ?_, ?_⟩
  · exact (hP.prod (hP.biUnion fun x _ => Set.finite_Iio (minimalPeriod T (q x)))).subset
      fun v hv => ⟨hC hv.1, Set.mem_biUnion (hC hv.1) hv.2⟩
  · rintro ⟨x, i⟩ ⟨hx, hi⟩ ⟨y, j⟩ ⟨hy, hj⟩ h
    dsimp only at *
    obtain rfl : x = y := hb.injOn hx hy <| by
      simpa only [periodicOrbit_apply_iterate_eq (hq _ (hC hx)),
        periodicOrbit_apply_iterate_eq (hq _ (hC hy))] using congrArg (periodicOrbit T) h
    rw [(iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h]
  · intro x hx m hm k
    obtain ⟨y, hy, h⟩ := hb.surjOn ⟨x, hx, rfl⟩
    dsimp only at h
    rw [← periodicOrbit_length, ← h, periodicOrbit_length] at hm
    obtain ⟨i, hi, e⟩ : ∃ i < minimalPeriod T (q y), T^[i] (q y) = T^[k] (q x) := by
      obtain ⟨i, hi⟩ := (mem_periodicOrbit_iff (hq y (hC hy))).1
        (h ▸ (mem_periodicOrbit_iff (hq x hx)).2 ⟨k, rfl⟩)
      exact ⟨_, Nat.mod_lt i (minimalPeriod_pos_of_mem_periodicPts (hq y (hC hy))),
        iterate_mod_minimalPeriod_eq.trans hi⟩
    by_cases him : i + m ≤ minimalPeriod T (q y)
    · exact ⟨0, m.zero_le, y, hC hy, i, e, fun t ht => ⟨hy, by dsimp only; omega⟩⟩
    · refine ⟨minimalPeriod T (q y) - i, by omega, y, hC hy, 0, ?_,
        fun t ht => ⟨hy, by dsimp only; omega⟩⟩
      rw [add_comm, iterate_add_apply, ← e, ← iterate_add_apply, Nat.sub_add_cancel hi.le,
        iterate_minimalPeriod, iterate_zero_apply]

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
