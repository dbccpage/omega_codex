import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part02

namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function
open scoped Classical
theorem exists_common_ne_zero_multiple {I H : Type} [Fintype I] {P : I → ℤ → H → Prop} (f : ℤ → H → H) (m : ∀ i N x c, P i N x → P i (c * N) (f c x)) (h : ∀ i, ∃ N ≠ 0, ∃ x, P i N x) : ∃ N ≠ 0, ∃ x : I → H, ∀ i, P i N (x i) := by
  choose N u x v using h
  exact ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => u i, _, fun i => Finset.prod_erase_mul _ N (Finset.mem_univ i) ▸ m i _ _ _ (v i)⟩
theorem sum_smul_pi_single_eq {m n₀ : ℕ} {H : Type} [AddCommGroup H] (J : Fin n₀ → H) (ν : Fin m × Fin n₀ → ℤ) : ∑ p, ν p • Pi.single (M := fun _ => H) p.1 (J p.2) = fun i => ∑ t, ν (i, t) • J t := funext fun i => by
  simp only [Fintype.sum_prod_type_right, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem exists_combination_comp_eq_smul_and_annihilates {C E Z V : Type} [Field C] [CharZero C] [AddCommGroup E] [Module C E] [AddCommGroup Z] [Module C Z] [AddCommGroup V] [Module C V] {m n₀ : ℕ} {L : AddSubgroup (Z →ₗ[C] E)} {J : Fin n₀ → Z →ₗ[C] E} {J' : Fin n₀ → E →ₗ[C] Z} (ι : Fin m → V →ₗ[C] Z) {q : Fin 2 → End C E}
    (li : LinearIndependent C ![1, q 0, q 1, q 0 * q 1]) (hq : (∀ e, q 0 (q 1 e) = -q 1 (q 0 e)) ∧ ∃ μ : Fin 2 → ℤ, ∀ i, μ i ≠ 0 ∧ ∀ e, q i (q i e) = μ i • e) (w : ∀ j ∈ L, ∀ t, q t ∘ₗ j ∈ L)
    (s1 : ∀ t, J t ∈ L ∧ ∀ j ∈ L, ∃ N : ℤ, N ≠ 0 ∧ N • (j ∘ₗ J' t) ∈ AddSubgroup.closure {1, q 0, q 1, q 0 * q 1}) (s2 : ∀ j ∈ L, ∃ N ≠ (0 : ℤ), ∃ x : Fin n₀ → ℤ, ∑ t, x t • J t = N • j)
    (s4 : ∀ n : Fin m → Fin n₀ → ℤ, ∑ s, (∑ i, n s i • J i) ∘ₗ (∑ i, n s i • J' i) = 0 → ∀ s, ∑ i, n s i • J i = 0) : ∀ j : Fin m → L, ∃ N ≠ (0 : ℤ), ∃ ν : Fin m × Fin n₀ → ℤ, ∑ i, (∑ t, ν (i, t) • J t) ∘ₗ ι i = N • ∑ i, (j i).1 ∘ₗ ι i ∧ ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t = 0 := by
  obtain ⟨ac, μ, hμ⟩ := hq
  obtain ⟨ch, c1, c2⟩ := exists_int_valued_form_nondegenerate_on_span li (LinearMap.ext fun e => (neg_eq_iff_eq_neg.1 (ac e).symm :)) (LinearMap.ext (hμ 0).2) (LinearMap.ext (hμ 1).2) (hμ 0).1 (hμ 1).1
  have sa : ∀ j : Fin m → L, ∃ N ≠ (0 : ℤ), ∃ ν : Fin m → Fin n₀ → ℤ, ∀ i, ∑ t, ν i t • J t = N • (j i).1 := fun j => exists_common_ne_zero_multiple (· • ·) (fun i N x c o => by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, o, mul_smul])
    fun i => s2 _ (j i).2
  have bs : ∀ (ν : Fin m × Fin n₀ → ℤ), (∀ κ : Fin m × Fin n₀ → ℤ, ∑ i, (∑ t, κ (i, t) • J t) ∘ₗ ι i = 0 → ch (∑ i, (∑ t, κ (i, t) • J t) ∘ₗ ∑ t, ν (i, t) • J' t) = 0) →
      ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t = 0 := fun ν h => by
    have A : ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ch (∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t) = 0 := fun j o => by
      obtain ⟨N, u, x, v⟩ := sa j
      have := h (uncurry x)
      simp only [uncurry, v, LinearMap.smul_comp, ← Finset.smul_sum, o, smul_zero, map_zsmul] at this
      exact (smul_eq_zero_iff_right u).1 (this trivial)
    have B : ∀ (x : End C _) (j : Fin m → L), (∀ i, x ∘ₗ (j i).1 ∈ L) → ∑ i, (j i).1 ∘ₗ ι i = 0 → ch (x * ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t) = 0 := fun x j u o => by
      rw [Finset.mul_sum]
      exact A (fun i => ⟨_, u i⟩) (LinearMap.ext fun y => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, LinearMap.zero_apply, map_zero] using congrArg (fun f => x (f y)) o)
    refine fun j o => c2 _ (sum_mem fun i _ => ?_) (A j o) (B _ j (fun i => (w _ (j i).2) 0) o) (B _ j (fun i => (w _ (j i).2) 1) o) (B (q 0 * q 1) j (fun i => (w _ ((w _ (j i).2) 1)) 0) o)
    rw [← LinearMap.llcomp_apply', map_sum]
    refine sum_mem fun t _ => ?_
    obtain ⟨N, u, v⟩ := (s1 t).2 _ (j i).2
    rw [map_zsmul]
    exact zsmul_mem ((Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 u : (N : C) ≠ 0)).1 (by rw [Int.cast_smul_eq_zsmul]; exact (AddSubgroup.closure_le (Submodule.span C {1, q 0, q 1, q 0 * q 1}).toAddSubgroup).2 Submodule.subset_span v)) _
  have jl : ∀ x : Fin n₀ → ℤ, ∑ t, x t • J t ∈ L := fun x => sum_mem fun t _ => zsmul_mem (s1 t).1 _
  exact fun j => by
    obtain ⟨N, u, x, v⟩ := sa j
    have := exists_integer_combination_orthogonal (C := C) (fun p : Fin m × Fin n₀ => Pi.single (M := fun _ => Z →ₗ[C] E) p.1 (J p.2)) (fun p => Pi.single (M := fun _ => _) p.1 (J' p.2)) (.mk' (fun j => ∑ i, j i ∘ₗ ι i) fun _ _ => by simp only [Pi.add_apply, LinearMap.add_comp, Finset.sum_add_distrib])
      (.mk' (fun j => .mk' (fun j' => ch (∑ i, j i ∘ₗ j' i)) fun _ _ => by simp only [Pi.add_apply, LinearMap.comp_add, Finset.sum_add_distrib, map_add]) fun _ _ => AddMonoidHom.ext fun _ => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply, LinearMap.add_comp, Finset.sum_add_distrib, map_add]) (fun s t => by
      obtain ⟨N, u, v⟩ := (s1 t.2).2 _ (s1 s.2).1
      obtain ⟨z, y⟩ := c1 _ v
      rw [map_zsmul, zsmul_eq_mul, mul_comm, ← eq_div_iff (Int.cast_ne_zero.2 u)] at y
      refine ⟨if s.1 = t.1 then z / N else 0, ?_⟩
      rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, Finset.sum_eq_single s.1 (fun i _ o => by rw [Pi.single_eq_of_ne o, LinearMap.zero_comp]) (by simp), Pi.single_eq_same, Pi.single_apply]
      split_ifs <;> simp [y])
    simp only [sum_smul_pi_single_eq, AddMonoidHom.mk'_apply] at this
    obtain ⟨N', u', ν, y, z⟩ := this (fun ν o h => funext (s4 (curry ν) (bs ν h (fun i => ⟨_, jl _⟩) o))) (uncurry x)
    exact ⟨_, mul_ne_zero u' u, ν, by simp only [y, uncurry, v, LinearMap.smul_comp, ← Finset.smul_sum, mul_smul], bs ν z⟩
end ProPGrothendieck.ProPGrothendieckLemmas
