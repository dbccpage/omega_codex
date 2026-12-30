import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.OpenCell.ShortRoots

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorOpenCell
open GeneralLinearForms.SpinorDefinitions

variable {K : Type} [Field K] {n : ℕ} {d : Bool}

theorem card_ne_zero {B : Fin (2 ^ n)} (h : B ≠ ix n ∅) : ((ix n).symm B).card ≠ 0 := by
  intro h0
  apply h
  rw [Finset.card_eq_zero] at h0
  rw [← h0, Equiv.apply_symm_apply]

theorem pair_of_card (C : Finset (Fin n)) (h : C.card = 2) : ∃ a b, a < b ∧ C = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm a b⟩

theorem conj_e (hrel : GeneralLinearForms.SpinorGroup.Rel K n) (g : SpinorGL K n) (hg : g ∈ SpinorNormaliser K n d)
    (h0 : g.val (ix n ∅) (ix n ∅) ≠ 0)
    (h1 : d = true → ∀ m, g.val (ix n ∅) (ix n {m}) = 0)
    (h2 : ∀ C : Finset (Fin n), C.card = 2 → g.val (ix n ∅) (ix n C) = 0) (i : Fin n) :
    ∃ c : Fin n → K, (g⁻¹).val * eM K i * g.val = lc (eM K) c := by
  have hg' : ∀ A : SpinorMatrix K n, InV d A ↔ InV d ((g⁻¹).val * A * g.val) := hg
  have hv : InV d ((g⁻¹).val * eM K i * g.val) := (hg' (eM K i)).1
    ⟨Pi.single i 1, 0, 0, by rw [lc_single, lc_zero, zero_smul, add_zero, add_zero], fun _ => rfl⟩
  have hpA : g.val (ix n ∅) ᵥ* ((g⁻¹).val * eM K i * g.val) = 0 := by
    rw [← row_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, row_mul, hrel.vacuumVectorRelations.1 i, zero_vecMul]
  generalize (g⁻¹).val * eM K i * g.val = A at hv hpA ⊢
  obtain ⟨x, y, t, hA, ht⟩ := hv
  have hco := hrel.co x y t A hA
  have ht0 : t = 0 := by
    cases d
    · exact ht rfl
    · have e := congrFun hpA (ix n ∅)
      simp only [vecMul, dotProduct, Pi.zero_apply] at e
      rw [Finset.sum_eq_single (ix n ∅), hco.1] at e
      · exact (mul_eq_zero.1 e).resolve_left h0
      · intro B _ hB
        have hc := card_ne_zero hB
        by_cases hc1 : ((ix n).symm B).card = 1
        · obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hc1
          have : B = ix n {m} := by rw [← hm, Equiv.apply_symm_apply]
          rw [this, h1 rfl m, zero_mul]
        · rw [apply_eq_mul_parity_of_card_ne_succ hA B (ix n ∅) (by simp only [Equiv.symm_apply_apply, Finset.card_empty]; omega)
            (by simp only [Equiv.symm_apply_apply, Finset.card_empty]; omega), pM_apply_eq_zero_of_ne hB,
            mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hy0 : y = 0 := by
    funext j
    have e := congrFun hpA (ix n {j})
    simp only [vecMul, dotProduct, Pi.zero_apply] at e
    rw [Finset.sum_eq_single (ix n ∅), (hco.2 j).1] at e
    · exact (mul_eq_zero.1 e).resolve_left h0
    · intro B _ hB
      have hc := card_ne_zero hB
      by_cases hc2 : ((ix n).symm B).card = 2
      · rw [show B = ix n ((ix n).symm B) by simp, h2 _ hc2, zero_mul]
      · rw [apply_eq_mul_parity_of_card_ne_succ hA B (ix n {j})
          (by simp only [Equiv.symm_apply_apply, Finset.card_singleton]; omega)
          (by simp only [Equiv.symm_apply_apply, Finset.card_singleton]; omega), ht0, zero_mul,
          mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨x, by rw [hA, hy0, ht0, lc_zero, zero_smul, add_zero, add_zero]⟩

theorem key (hrel : GeneralLinearForms.SpinorGroup.Rel K n) (g : SpinorGL K n) (hg : g ∈ SpinorNormaliser K n d)
    (h0 : g.val (ix n ∅) (ix n ∅) ≠ 0)
    (h1 : d = true → ∀ m, g.val (ix n ∅) (ix n {m}) = 0)
    (h2 : ∀ C : Finset (Fin n), C.card = 2 → g.val (ix n ∅) (ix n C) = 0) :
    ∀ B ≠ oo n, g.val (oo n) B = 0 := by
  choose c hc using conj_e hrel g hg h0 h1 h2
  have hconj : ∀ x : Fin n → K,
      (g⁻¹).val * lc (eM K) x * g.val = lc (eM K) (x ᵥ* Matrix.of c) := by
    intro x
    have lhs : (g⁻¹).val * lc (eM K) x * g.val = ∑ i, x i • lc (eM K) (c i) := by
      rw [lc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, hc i]
    rw [lhs]
    simp only [lc, vecMul, dotProduct, Matrix.of_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have hinj : Function.Injective (Matrix.vecMulLinear (Matrix.of c)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have e := hconj x
    rw [← vecMulLinear_apply, hx, lc_zero] at e
    have e2 : lc (eM K) x = 0 := by
      have := congrArg (fun M => g.val * M * (g⁻¹).val) e
      simpa [mul_assoc] using this
    funext i
    have := ((hrel.co x 0 0 (lc (eM K) x) (by simp [lc_zero])).2 i).2
    rw [e2] at this
    simpa using this.symm
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  have hpe : ∀ j, g.val (ix n ∅) ᵥ* eM K j = 0 := by
    intro j
    obtain ⟨x, hx⟩ := hsurj (Pi.single j 1)
    have e := hconj x
    rw [← vecMulLinear_apply, hx, lc_single] at e
    rw [← e, ← row_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, row_mul, lc_row]
    have hv0 : ∀ i, eM K i (ix n ∅) = 0 := hrel.vacuumVectorRelations.1
    rw [Finset.sum_congr rfl fun i _ => by rw [hv0 i, smul_zero], Finset.sum_const_zero,
      zero_vecMul]
  intro B hB
  obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty (s := (ix n).symm B) fun h =>
    hB (by rw [← Equiv.apply_symm_apply (ix n) B, h])
  have := congrFun (hpe j) (ix n (((ix n).symm B).erase j))
  rw [ve, if_pos (Finset.notMem_erase j _), Finset.insert_erase hj, Equiv.apply_symm_apply,
    Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

end GeneralLinearForms.Proofs₂.SpinorOpenCell
