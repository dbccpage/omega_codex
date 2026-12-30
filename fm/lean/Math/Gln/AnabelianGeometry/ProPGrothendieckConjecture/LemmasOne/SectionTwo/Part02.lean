import Mathlib

namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module
theorem eq_zero_of_mem_span_of_le_finrank {K U W : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] {n : ℕ} {s : Set U} (h : ∀ x : Fin (n + 1) → U, (∀ i, x i ∈ s) → ¬ LinearIndependent K x) (P : U →ₗ[K] W) {B : Submodule K W}
    (b : B ≤ (Submodule.span K s).map P) (r : n ≤ finrank K B) {x} (m : x ∈ Submodule.span K s) (o : P x = 0) : x = 0 := by
  obtain ⟨t, a, c, d⟩ := exists_linearIndependent K s
  have e : IsEmpty (Fin (n + 1) ↪ t) := ⟨fun f => h (fun i => f i) (fun i => a (f i).2) (d.comp f f.injective)⟩
  have : Finite t := by_contra fun q => have := not_finite_iff_infinite.1 q; e.false (Fin.valEmbedding.trans (Infinite.natEmbedding t))
  have := Fintype.ofFinite t
  have f : Fintype.card t ≤ n := by_contra fun q => e.false (Function.Embedding.nonempty_of_card_le (by simpa using q)).some
  rw [← c] at b m
  have := FiniteDimensional.span_of_finite K t.toFinite
  have g := (P.domRestrict (Submodule.span K t)).finrank_range_add_finrank_ker
  have u := finrank_span_le_card (R := K) t
  have v := Submodule.finrank_mono b
  rw [LinearMap.range_domRestrict] at g
  rw [Set.toFinset_card] at u
  exact congrArg Subtype.val ((Submodule.finrank_eq_zero.1 (by omega) : LinearMap.ker _ = ⊥).le (show (⟨x, m⟩ : Submodule.span K t) ∈ LinearMap.ker (P.domRestrict _) from o))
theorem exists_integer_combination_orthogonal {I H H' G C : Type} [Fintype I] [Field C] [CharZero C] [AddCommGroup H] [Module C H] [AddCommGroup H'] [Module C H'] [AddCommGroup G] [Module C G] (J : I → H) (J' : I → H') (ρ : H →+ G) (b : H →+ H' →+ C) (q : ∀ s t, ∃ c : ℚ, b (J s) (J' t) = c)
    (h : ∀ n : I → ℤ, ρ (∑ i, n i • J i) = 0 → (∀ κ : I → ℤ, ρ (∑ i, κ i • J i) = 0 → b (∑ i, κ i • J i) (∑ i, n i • J' i) = 0) → ∑ i, n i • J i = 0) (n : I → ℤ) :
    ∃ N ≠ (0 : ℤ), ∃ n' : I → ℤ, ρ (∑ i, n' i • J i) = N • ρ (∑ i, n i • J i) ∧ ∀ κ : I → ℤ, ρ (∑ i, κ i • J i) = 0 → b (∑ i, κ i • J i) (∑ i, n' i • J' i) = 0 := by
  let _ := Module.compHom H (algebraMap ℚ C)
  let _ := Module.compHom H' (algebraMap ℚ C)
  let _ := Module.compHom G (algebraMap ℚ C)
  classical
  choose c hc using q
  let a := Fintype.linearCombination ℚ J
  let a' := Fintype.linearCombination ℚ J'
  let β : (I → ℚ) →ₗ[ℚ] (I → ℚ) →ₗ[ℚ] ℚ := Matrix.toLinearMap₂' ℚ (Matrix.of c)
  have e : ∀ x y, b (a x) (a' y) = β x y := fun x y => by
    have : ∀ (r : ℚ) u v, b (r • u) v = r • b u v := fun r u v => map_rat_smul (b.flip v) r u
    rw [Matrix.toLinearMap₂'_apply, Fintype.linearCombination_apply, map_sum, AddMonoidHom.finsetSum_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [this, Fintype.linearCombination_apply, map_sum, Finset.smul_sum, Rat.cast_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_rat_smul, hc]; simp [Rat.smul_def]
  have z : ∀ n : I → ℤ, a (Int.cast ∘ n) = ∑ i, n i • J i ∧ a' (Int.cast ∘ n) = ∑ i, n i • J' i := fun n => by simp [a, a', Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have d : ∀ x : I → ℚ, ∃ N ≠ (0 : ℤ), ∃ n : I → ℤ, Int.cast ∘ n = N • x := fun x => by
    obtain ⟨N, u⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    choose n u using u
    exact ⟨N, nonZeroDivisors.ne_zero N.2, n, funext u⟩
  let K := LinearMap.ker (ρ.toRatLinearMap ∘ₗ a)
  let φ := (β.domRestrict K).flip
  have k : ∀ x n, φ x = 0 → ∀ N : ℤ, Int.cast ∘ n = N • x → ∀ κ : I → ℤ, ρ (∑ i, κ i • J i) = 0 → b (∑ i, κ i • J i) (∑ i, n i • J' i) = 0 := fun x n o N u κ v => by
    rw [← (z κ).1, ← (z n).2, e, u, map_zsmul, show β (Int.cast ∘ κ) x = 0 from LinearMap.congr_fun o ⟨_, (congrArg ρ (z κ).1).trans v⟩, smul_zero, Rat.cast_zero]
  have an : ∀ x, φ x ∈ (LinearMap.ker (a.domRestrict K)).dualAnnihilator := fun x => (Submodule.mem_dualAnnihilator _).2 fun y o => Rat.cast_injective (α := C) ((e y x).symm.trans (by rw [show a y = 0 from o]; simp))
  have le : LinearMap.ker (φ.domRestrict K) ≤ LinearMap.ker (a.domRestrict K) := fun x o => by
    obtain ⟨N, N0, m, u⟩ := d x
    have := h m (by rw [← (z m).1, u, map_zsmul, map_zsmul, show ρ (a x) = 0 from x.2, smul_zero]) (k x m o N u)
    rw [← (z m).1, u, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at this
    exact (smul_eq_zero_iff_right (Int.cast_ne_zero.2 N0)).1 this
  obtain ⟨x, u⟩ := (Submodule.eq_of_le_of_finrank_le (show LinearMap.range (φ.domRestrict K) ≤ _ by rintro _ ⟨x, rfl⟩; exact an x) (by
    exact Nat.le_of_add_le_add_left ((Subspace.finrank_add_finrank_dualAnnihilator_eq _).trans_le ((φ.domRestrict K).finrank_range_add_finrank_ker.ge.trans ((add_comm ..).trans_le (Nat.add_le_add_right (Submodule.finrank_mono le) _)))))).ge (an (Int.cast ∘ n))
  obtain ⟨N, N0, m, v⟩ := d (Int.cast ∘ n - x.1)
  exact ⟨N, N0, m, by rw [← (z m).1, v, map_zsmul, map_zsmul, map_sub, map_sub, show ρ (a x) = 0 from x.2, sub_zero, (z n).1], k _ m (by rw [map_sub, ← u]; exact sub_self _) N v⟩
theorem exists_int_valued_form_nondegenerate_on_span {C R : Type} [Field C] [CharZero C] [Ring R] [Algebra C R] {i j : R} {m n : ℤ} (li : LinearIndependent C ![1, i, j, i * j]) (a : j * i = -(i * j)) (b : i * i = m • 1) (c : j * j = n • 1) (m0 : m ≠ 0) (n0 : n ≠ 0) :
    ∃ ch : R →ₗ[C] C, (∀ x ∈ AddSubgroup.closure {1, i, j, i * j}, ∃ k : ℤ, ch x = k) ∧ ∀ x ∈ Submodule.span C {1, i, j, i * j}, ch x = 0 → ch (i * x) = 0 → ch (j * x) = 0 → ch (i * (j * x)) = 0 → x = 0 := by
  obtain ⟨ch, h⟩ := (Finsupp.lapply 0 ∘ₗ li.repr).exists_extend
  have e : ∀ t, ch (![1, i, j, i * j] t) = Finsupp.single t (1 : C) 0 := fun t => (LinearMap.congr_fun h ⟨_, Submodule.subset_span ⟨t, rfl⟩⟩).trans (congrArg (· 0) (li.repr_eq_single t _ rfl))
  have e0 : ch 1 = 1 := by simpa using e 0
  have e1 : ch i = 0 := by simpa using e 1
  have e2 : ch j = 0 := by simpa using e 2
  have e3 : ch (i * j) = 0 := by simpa using e 3
  refine ⟨ch, fun x o => ((AddSubgroup.closure_le ((Int.castAddHom C).range.comap ch.toAddMonoidHom)).2 (by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨1, by simp [e0]⟩, ⟨0, by simp [e1]⟩, ⟨0, by simp [e2]⟩, ⟨0, by simp [e3]⟩]) o).imp fun _ => Eq.symm, fun x o => ?_⟩
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton] at o
  obtain ⟨c0, _, ⟨c1, _, ⟨c2, _, ⟨c3, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := o
  have b' : i * (i * j) = m • j := by rw [← mul_assoc, b, smul_one_mul]
  have c' : j * (i * j) = -(n • i) := by rw [← mul_assoc, a, neg_mul, mul_assoc, c, mul_smul_one]
  simp only [mul_add, mul_smul_comm, mul_one, mul_neg, a, b, c, b', c', map_add, map_smul, map_neg, map_zsmul, e0, e1, e2, e3]
  simp +contextual [m0, n0]
end ProPGrothendieck.ProPGrothendieckLemmas
