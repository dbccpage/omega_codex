import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Centralizers

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
theorem m1_of : MagnusEmbeddingsExist → G1 → M1 := by
  intro ma g1 p _ Q _ _ _ _ _ _ n x mk pp c ⟨_, u, hu⟩ h0
  obtain ⟨μ, hμ⟩ := ma p Q n x mk pp
  obtain ⟨pz, lf, -, -, -, hk⟩ := g1 p Q n x mk pp
  have n3 := mk.1
  let o : Fin n := ⟨2, by omega⟩
  obtain ⟨-, -, h1, -, -, hl, -⟩ := hμ o
  choose L hL hm using hl
  have D : ∀ j k l, IsMarkDifferenceCharacter p x j k l → ∀ y, (l y).toAdd = (L j y).toAdd - (L k y).toAdd := fun j k l h y => by
    rw [(lf j k).unique h (y₂ := L j / L k) ⟨(hL j).1.div' (hL k).1, fun m => by simp [(hL _).2]⟩]; simp
  have U : ∀ i, c (x i) = u i * x i * (u i)⁻¹ := fun i => by
    obtain ⟨e, -, a, b⟩ := hu i
    rw [a] at b; conv_rhs => rw [b]
    group
  let a := fun i j => (L j (u i)).toAdd
  have A : ∀ i i' j k, i ≠ j → i ≠ k → i' ≠ j → i' ≠ k → a i j - a i k = a i' j - a i' k := fun i i' j k a1 a2 a3 a4 => by
    obtain ⟨l, h, -⟩ := lf j k
    have := (hk i i' j k ⟨a1, a2, a3, a4⟩).1 c 1 u l hu h
    rwa [h0 i i' j k ⟨a1, a2, a3, a4⟩, D j k l h, D j k l h, eq_comm, sub_eq_zero] at this
  have E : ∀ s : Finset (Fin n), s.card < n → ∃ i, i ∉ s := fun s h => by
    by_contra! H; rw [Finset.eq_univ_of_forall H] at h; simp at h
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ_[p], ∀ i j k, i ≠ j → i ≠ k → a i j + d j = a i k + d k := by
    rcases n3.eq_or_lt with rfl | n4
    · have m : ∀ y z, μ o (y * z) [0, 1] = μ o y [0, 1] + μ o z [0, 1] + (L 0 y).toAdd * (L 1 z).toAdd := fun y z => by
        simp [mul_cons, h1, hm]; ring
      have iv : ∀ y, μ o y⁻¹ [0, 1] = (L 0 y).toAdd * (L 1 y).toAdd - μ o y [0, 1] := fun y => by
        have := m y y⁻¹; simp at this; linear_combination -this
      have r : x 0 * x 1 * x 2 = 1 := by simpa [List.ofFn_succ, mul_assoc] using mk.2.1
      have r1 := congrArg (fun y => μ o y [0, 1]) r
      have r2 := congrArg (fun y => μ o (c y) [0, 1]) r
      simp only [map_mul c, U, m, iv, map_mul (L _), map_inv, toAdd_mul, toAdd_inv, (hL _).2, map_one] at r1 r2
      simp [o] at r1 r2
      have z : ∀ i, a i 2 = 0 := fun i => (D _ _ _ (hL o) (u i)).trans (sub_self _)
      have k : a 2 0 - a 2 1 + a 0 1 - a 1 0 = 0 := by simp only [a]; linear_combination r1 - r2
      refine ⟨![-a 1 0, -a 0 1, 0], fun i j k => ?_⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [z] <;> first | linear_combination k | linear_combination -k
    · choose f hf using fun j => E {j, o} (Finset.card_le_two.trans_lt (by omega))
      refine ⟨fun j => a (f j) o - a (f j) j, fun i j k a1 a2 => ?_⟩
      obtain ⟨m, hm⟩ := E {j, k, o} (Finset.card_le_three.trans_lt n4)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm hf
      linear_combination A i m j k a1 a2 hm.1 hm.2.1 + A m _ j o hm.1 hm.2.2 (hf j).1 (hf j).2 - A m _ k o hm.2.1 hm.2.2 (hf k).1 (hf k).2
  choose P hP _ using pz
  choose f hf using fun j => E {j} (by simp; omega)
  simp only [Finset.mem_singleton] at hf
  have q : ∀ j, (L j (List.ofFn fun m => P (x m) (d m)).prod).toAdd = d j - d o := fun j => by
    simp [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, toAdd_map_eq_mul_of_padicPow (hP _ _) (hL j).1, (hL j).2, mul_sub]
  refine ⟨(List.ofFn fun m => P (x m) (d m)).prod, fun i => (List.ofFn fun m => P (x m) (d m)).prod * u i * P (x i) (a i (f i) + d (f i) - a i i - d i), fun i => ?_, fun i j k l h => ?_⟩
  · obtain ⟨e, ec, e1, e2⟩ := hP (x i) (a i (f i) + d (f i) - a i i - d i)
    refine ⟨e, ec, e1, ?_⟩
    simp only [MulAut.mul_apply, MulAut.conj_apply, U, ← e2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [← e1, ← map_mul, mul_comm, map_mul, inv_mul_cancel_left]
  · have w : ∀ j, d j + a i j + (if i = j then a i (f i) + d (f i) - a i i - d i else 0) = a i (f i) + d (f i) := fun j => by
      split_ifs with h
      · subst h; ring
      · linear_combination hd i j (f i) h (Ne.symm (hf i))
    refine Multiplicative.toAdd.injective ?_
    simp only [D j k l h, map_mul, toAdd_mul, q, toAdd_map_eq_mul_of_padicPow (hP _ _) (hL _).1, (hL _).2, mul_sub, mul_ite, mul_one, mul_zero, toAdd_one]
    linear_combination w j - w k
end ProPGrothendieck.MarkedLine
