import Gln.ForMathlib.NumberTheory.SphericalFunctions.HallLittlewood
import Gln.ForMathlib.Analysis.WeylIntegration.Defs

open Finset MvPolynomial Matrix

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem shift {F : (Fin n → ℕ) → A} {u : Aˣ} {m : Fin n → ℤ}
    (hF : ∀ (N : ℤ) (k : ℕ),
      F (fun i => (m i + N).toNat + k) = u ^ k * F fun i => (m i + N).toNat)
    {N : ℤ} (hN : ∀ i, 0 ≤ m i + N) :
    (u ^ (-∑ i, |m i|) : Aˣ) * F (fun i => (m i + ∑ i, |m i|).toNat) =
      (u ^ (-N) : Aˣ) * F fun i => (m i + N).toNat := by
  have key {N N' : ℤ} (hN : ∀ i, 0 ≤ m i + N) (h : N ≤ N') :
      (u ^ (-N') : Aˣ) * F (fun i => (m i + N').toNat) =
        (u ^ (-N) : Aˣ) * F fun i => (m i + N).toNat := by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    rw [show (fun i => (m i + (N + k)).toNat) = fun i => (m i + N).toNat + k from
      funext fun i => by have := hN i; omega, hF, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
    congr 3
    ring
  rcases le_total N (∑ i, |m i|) with h | h
  · exact key hN h
  · refine (key (fun i => ?_) h).symm
    have := single_le_sum (f := fun i => |m i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (m i)
    omega

private theorem symmetrizeLaurent_eq (t : A) (m : Fin n → ℤ) (z : Fin n → Aˣ) {N : ℤ}
    (hN : ∀ i, 0 ≤ m i + N) :
    symmetrizeLaurent t m z = ((∏ i, z i) ^ (-N) : Aˣ) *
      eval (fun i => (z i : A)) (symmetrize t (∏ i, X i ^ (m i + N).toNat)) := by
  refine shift (F := fun l => eval (fun i => (z i : A)) (symmetrize t (∏ i, X i ^ l i)))
    (fun N k => ?_) hN
  simp only [pow_add, prod_mul_distrib, prod_pow]
  rw [mul_comm, symmetrize_mul t ((symmetricSubalgebra _ A).pow_mem isSymmetric_prod_X k)]
  simp

theorem exists_shift (m : Fin n → ℤ) : ∃ N : ℤ, ∀ i, 0 ≤ m i + N :=
  ⟨∑ i, |m i|, fun i => by
    have := single_le_sum (f := fun i => |m i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (m i)
    omega⟩

private theorem antitone_toNat_add {l : Fin n → ℤ} (hl : Antitone l) (N : ℤ) :
    Antitone fun i => (l i + N).toNat := fun _ _ h => Int.toNat_le_toNat (by simpa using hl h)

theorem esymm_mul_symmetrizeLaurent (t : A) (m : Fin n → ℤ) (z : Fin n → Aˣ) (r : ℕ) :
    eval (fun i => (z i : A)) (esymm (Fin n) A r) * symmetrizeLaurent t m z =
      ∑ S ∈ powersetCard r univ, symmetrizeLaurent t (m + fun i => if i ∈ S then 1 else 0) z := by
  obtain ⟨N, hN⟩ := exists_shift m
  rw [symmetrizeLaurent_eq t m z hN, mul_left_comm, ← map_mul,
    ← symmetrize_mul t (esymm_isSymmetric _ _ _), esymm, sum_mul, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [symmetrizeLaurent_eq t _ z (N := N) fun i => by
    have := hN i; rw [Pi.add_apply]; split_ifs <;> omega]
  congr 3
  rw [← prod_ite_mem_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have := hN i
  rw [Pi.add_apply]
  split_ifs
  · rw [← pow_succ']
    congr 1
    omega
  · rw [one_mul, add_zero]

theorem symmetrizeLaurent_swap (t : A) {m : Fin n → ℤ} (z : Fin n → Aˣ) {i j : Fin n}
    (hij : j.val = i.val + 1) (hm : m j = m i + 1) :
    symmetrizeLaurent t m z = t * symmetrizeLaurent t (m ∘ Equiv.swap i j) z := by
  obtain ⟨N, hN⟩ := exists_shift (Function.update m j (m i))
  have hne : i ≠ j := fun h => by simp [h] at hij
  have hi : 0 ≤ m i + N := by simpa using hN j
  have hN' (a) : 0 ≤ m a + N := by
    by_cases ha : a = j
    · rw [ha]; omega
    · simpa [ha] using hN a
  have h := symmetrize_swap t hij
    (f := ∏ a, X a ^ (Function.update m j (m i) a + N).toNat) (by
      simp only [map_prod, map_pow, rename_X]
      refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun a => ?_
      congr 3
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp [*])
  have hX (b : Fin n) (e : Fin n → ℕ) : (X b : MvPolynomial (Fin n) A) * ∏ a, X a ^ e a =
      ∏ a, X a ^ (e a + if a = b then 1 else 0) := by
    simp only [pow_add, prod_mul_distrib]
    simp [mul_comm]
  rw [sub_mul, mul_assoc, ← smul_eq_C_mul, map_sub, map_smul, sub_eq_zero, hX, hX] at h
  have h₁ (a) : (Function.update m j (m i) a + N).toNat + (if a = j then 1 else 0) =
      (m a + N).toNat := by
    by_cases ha : a = j
    · simp only [ha, Function.update_self, if_true]; omega
    · simp [ha]
  have h₂ (a) : (Function.update m j (m i) a + N).toNat + (if a = i then 1 else 0) =
      ((m ∘ Equiv.swap i j) a + N).toNat := by
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁, Function.update_of_ne hne]; omega
    · simp [h₂]
    · simp [h₂]
  simp only [h₁, h₂] at h
  rw [symmetrizeLaurent_eq t m z hN', symmetrizeLaurent_eq t (m ∘ _) z fun a => hN' _,
    mul_left_comm, h, smul_eval]

theorem hallLittlewoodLaurent_eq (t : A) {l : Fin n → ℤ} (hl : Antitone l) (z : Fin n → Aˣ) {N : ℤ}
    (hN : ∀ i, 0 ≤ l i + N) :
    hallLittlewoodLaurent t l z = ((∏ i, z i) ^ (-N) : Aˣ) *
      eval (fun i => (z i : A)) (hallLittlewood t fun i => (l i + N).toNat) := by
  refine shift (F := fun l => eval (fun i => (z i : A)) (hallLittlewood t l)) (fun N k => ?_) hN
  rw [hallLittlewood_add_const t (antitone_toNat_add hl N)]
  simp

private theorem hallLittlewoodLaurent_zero (t : A) (z : Fin n → Aˣ) : hallLittlewoodLaurent t 0 z = 1 := by
  have h : (fun _ : Fin n => 0) = (0 : Fin n → ℕ) := rfl
  simp [hallLittlewoodLaurent, h, hallLittlewood_zero]

theorem symmetrizeLaurent_of_antitone (t : A) {l : Fin n → ℤ} (hl : Antitone l) (z : Fin n → Aˣ) :
    symmetrizeLaurent t l z = stabilizerFactor t l * hallLittlewoodLaurent t l z := by
  obtain ⟨N, hN⟩ := exists_shift l
  have h : stabilizerFactor t (fun i => (l i + N).toNat) = stabilizerFactor t l := by
    have he (i j) : (l i + N).toNat = (l j + N).toNat ↔ l i = l j := by
      have := hN i; have := hN j; omega
    rw [stabilizerFactor, stabilizerFactor, show (fun i => (l i + N).toNat) =
      (fun a => (a + N).toNat) ∘ l from rfl, ← image_image, prod_image]
    · refine prod_congr rfl fun a ha => ?_
      obtain ⟨j, -, rfl⟩ := mem_image.1 ha
      simp only [he]
    · intro a ha b hb h
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      exact (he i j).1 h
  rw [symmetrizeLaurent_eq t l z hN, hallLittlewoodLaurent_eq t hl z hN,
    symmetrize_prod_X_pow t (antitone_toNat_add hl N), map_mul, eval_C, h, mul_left_comm]

theorem symmetrizeLaurent_zero (t : A) (z : Fin n → Aˣ) :
    symmetrizeLaurent t 0 z = qFactorial t n := by
  simp [symmetrizeLaurent, symmetrize_one]

theorem symmetrizeLaurent_eq_sum {F : Type*} [Field F] (t : F) (m : Fin n → ℤ) {z : Fin n → Fˣ}
    (hz : Function.Injective z) :
    symmetrizeLaurent t m z = ∑ w : Equiv.Perm (Fin n), (∏ i, (z (w i) : F) ^ m i) *
      ∏ i, ∏ j ∈ Ioi i, (1 - t * (z (w j) / z (w i))) / (1 - z (w j) / z (w i)) := by
  obtain ⟨N, hN⟩ := exists_shift m
  rw [symmetrizeLaurent_eq t m z hN, eval_symmetrize t _
    (x := fun i => z i) (Units.val_injective.comp hz), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_assoc]
  congr 1
  · rw [← Equiv.prod_comp w z, ← prod_zpow, Units.coe_prod, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, eval_X, ← zpow_natCast, Int.toNat_of_nonneg (hN i), Units.val_zpow_eq_zpow_val,
      Function.comp_apply, ← zpow_add₀ (z _).ne_zero]
    congr 1
    ring
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [← mul_div_mul_left (1 - _) _ (z (w i)).ne_zero, mul_sub, mul_sub, mul_left_comm, mul_one,
      mul_div_cancel₀ _ (z (w i)).ne_zero]

theorem schurLaurent_eq_schur {l : Fin n → ℤ} (hl : Antitone l) {z : Fin n → ℂˣ}
    (hz : Function.Injective z) :
    schurLaurent l z = WeylIntegration.schur l fun i => z i := by
  have key {m : Fin n → ℤ} (hm : Antitone m) :
      (∏ i, ∏ j ∈ Ioi i, ((z i : ℂ) - z j)) * schurLaurent m z =
        WeylIntegration.alternant (m + WeylIntegration.delta n) fun i => z i := by
    obtain ⟨N, hN⟩ := exists_shift m
    have h := congrArg (eval fun i => (z i : ℂ))
      (vandermonde_mul_schurPolynomial (A := ℂ) (antitone_toNat_add hm N))
    rw [map_mul, RingHom.map_det] at h
    simp only [map_prod, map_sub, eval_X] at h
    rw [schurLaurent, hallLittlewoodLaurent_eq 0 hm z hN, mul_left_comm, ← schurPolynomial, h,
      ← prod_zpow, Units.coe_prod, ← det_mul_column, WeylIntegration.alternant]
    congr 1
    ext i j
    simp only [of_apply, RingHom.mapMatrix_apply, map_apply, map_pow, eval_X, Pi.add_apply,
      WeylIntegration.delta, Units.val_zpow_eq_zpow_val]
    rw [← zpow_natCast, ← zpow_add₀ (z i).ne_zero]
    congr 1
    have := hN j
    have := j.2
    omega
  have h0 : ∏ i, ∏ j ∈ Ioi i, ((z i : ℂ) - z j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 ((Units.val_injective.comp hz).ne (mem_Ioi.1 hj).ne)
  have h₁ := key (m := 0) antitone_const
  rw [schurLaurent, hallLittlewoodLaurent_zero, mul_one, zero_add] at h₁
  rw [WeylIntegration.schur, ← key hl, ← h₁, mul_div_cancel_left₀ _ h0]

end Science.SphericalFunctions
