import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.EliminationSteps
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

lemma step (c : Conj F k) (h2 : (2 : k) ≠ 0) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) (i : Fin N)
    (hgt : ∀ j, i < j → Settled s j) :
    ∃ u v, IsUnitriangularInversePair u v ∧ ∀ j, i ≤ j → Settled (v * s * bar c u) j := by
  classical
  by_cases hi : Settled s i
  · refine ⟨1, 1, UP_one, ?_⟩
    rw [bar_one, Matrix.one_mul, Matrix.mul_one]
    intro j hj
    rcases hj.lt_or_eq with h | h
    · exact hgt j h
    · exact h ▸ hi
  have hne : (Finset.univ.filter fun x => s i x ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have e := sum_mul_conj_entry_eq_ite c hs i i
    have h0 : ∀ x, s i x = 0 := fun x => by simpa using hemp (Finset.mem_univ x)
    simp [h0] at e
  set p := (Finset.univ.filter fun x => s i x ≠ 0).min' hne with hpdef
  have hp : s i p ≠ 0 := by
    have := Finset.min'_mem _ hne
    rw [← hpdef] at this
    simpa using this
  have hmin : ∀ x, x < p → s i x = 0 := by
    intro x hx; by_contra h
    have := Finset.min'_le (Finset.univ.filter fun x => s i x ≠ 0) x (by simpa using h)
    rw [← hpdef] at this
    exact absurd hx (not_lt.mpr this)
  have hpi : p ≤ i := by
    by_contra h; rw [not_le] at h
    exact hp (zero_of_settled_col c hs (hgt p h) hi)
  rcases hpi.lt_or_eq with hlt | heq
  · obtain ⟨u1, v1, hp1, hset1, hrow1, hcol1⟩ := exists_unitriangular_row_eq_single c hs hlt hi hmin hp
    have hs1 := mem_symmetricSpace_twistedConj c hs hp1
    by_cases hi1 : Settled (v1 * s * bar c u1) i
    · refine ⟨u1, v1, hp1, fun j hj => ?_⟩
      rcases hj.lt_or_eq with h | h
      · exact hset1 j (hgt j h)
      · exact h ▸ hi1
    · have hd1 : (v1 * s * bar c u1) i p ≠ 0 := by rw [hrow1 p, if_pos rfl]; exact hp
      obtain ⟨u2, v2, hp2, hset2, hi2⟩ := exists_unitriangular_settled_of_col_eq_zero c hs1 hlt hi1
        (fun x => by rw [hrow1 x, hrow1 p, if_pos rfl]) hd1 (fun h hh => hcol1 h (hgt h hh))
      refine ⟨u1 * u2, v2 * v1, UP_comp hp1 hp2, fun j hj => ?_⟩
      rw [← act_comp]
      rcases hj.lt_or_eq with h | h
      · exact hset2 j (hset1 j (hgt j h))
      · exact h ▸ hi2
  · have hrow : ∀ x, s i x = if x = i then s i i else 0 := by
      intro x
      rcases lt_trichotomy x i with h | h | h
      · rw [if_neg (ne_of_lt h)]; exact hmin x (heq ▸ h)
      · rw [if_pos h, h]
      · rw [if_neg (ne_of_gt h)]; exact zero_of_settled_col c hs (hgt x h) hi
    obtain ⟨u2, v2, hp2, hset2, hi2⟩ := exists_unitriangular_settled_of_settled_gt c h2 hs hi hrow (heq ▸ hp) hgt
    refine ⟨u2, v2, hp2, fun j hj => ?_⟩
    rcases hj.lt_or_eq with h | h
    · exact hset2 j (hgt j h)
    · exact h ▸ hi2

lemma reduce_aux (c : Conj F k) (h2 : (2 : k) ≠ 0) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) :
    ∀ n, n ≤ N → ∃ u v, IsUnitriangularInversePair u v ∧ ∀ j : Fin N, N - n ≤ j.val → Settled (v * s * bar c u) j := by
  intro n
  induction n with
  | zero => intro _; exact ⟨1, 1, UP_one, fun j hj => absurd j.isLt (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨u, v, hp, hset⟩ := ih (by omega)
    obtain ⟨u', v', hp', hset'⟩ := step c h2 (mem_symmetricSpace_twistedConj c hs hp) ⟨N - n - 1, by omega⟩
      (fun j hj => hset j (by rw [Fin.lt_def] at hj; simp at hj; omega))
    refine ⟨u * u', v' * v, UP_comp hp hp', fun j hj => ?_⟩
    rw [← act_comp]
    exact hset' j (by rw [Fin.le_def]; simp; omega)

theorem reduce (c : Conj F k) (h2 : (2 : k) ≠ 0) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) :
    ∃ u v, IsUnitriangularInversePair u v ∧ ∃ (π : Fin N → Fin N) (t : Fin N → k),
      ∀ i j, (v * s * bar c u : Matrix (Fin N) (Fin N) k) i j = if j = π i then t i else 0 := by
  obtain ⟨u, v, hp, hset⟩ := reduce_aux c h2 hs N le_rfl
  refine ⟨u, v, hp, fun i => Classical.choose (hset i (by omega)),
    fun i => (v * s * bar c u : Matrix (Fin N) (Fin N) k) i (Classical.choose (hset i (by omega))), ?_⟩
  intro i j
  have h := (Classical.choose_spec (hset i (by omega))).1 j
  split_ifs with hj
  · rw [hj]
  · by_contra hne; exact hj (h.1 hne)

end ArtinGaloisProofs.ka1
