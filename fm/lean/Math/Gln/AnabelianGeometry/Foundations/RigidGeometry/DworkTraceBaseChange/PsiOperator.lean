import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace PsiSumBaseChange

open Finset

variable {A : Type} [CommRing A] {q : ℕ} [NeZero q]

theorem dec_psi (D : PsiSemilinearData.Dat A q) (b : A) :
    ∃ d : Fin q → A, b = ∑ i, D.si (d i) * D.y ^ (i : ℕ) ∧
      d ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ = PsiSemilinearData.psi D b := by
  obtain ⟨d, hd⟩ := D.dec.2 b
  refine ⟨d, hd.symm, ?_⟩
  unfold PsiSemilinearData.psi
  have : (Equiv.ofBijective _ D.dec).symm b = d := by
    rw [Equiv.symm_apply_eq]; exact hd.symm
  rw [this]

theorem sum_reindex {M : Type} [AddCommMonoid M] (Q : ℕ) (G : ℕ → M) :
    ∀ q : ℕ, ∑ l ∈ range (Q * q), G l = ∑ i ∈ range q, ∑ j ∈ range Q, G (j + Q * i)
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_reindex Q G q, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm]

theorem exp (D : PsiSemilinearData.Dat A q) (h : D.si D.y = D.y ^ q) :
    ∀ (m : ℕ) (a : A), ∃ c : ℕ → A,
      a = ∑ j ∈ range (q ^ m), (D.si ^ m) (c j) * D.y ^ j ∧ c 0 = (PsiSemilinearData.psi D)^[m] a
  | 0, a => ⟨fun _ => a, by simp, rfl⟩
  | m + 1, a => by
    obtain ⟨c, hc, hc0⟩ := exp D h m a
    choose d hd hd0 using fun j => dec_psi D (c j)
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hQ : 0 < q ^ m := pow_pos hq m
    refine ⟨fun l => if hl : l / q ^ m < q then d (l % q ^ m) ⟨l / q ^ m, hl⟩ else 0, ?_, ?_⟩
    · have hym : (D.si ^ m) D.y = D.y ^ (q ^ m) := by
        clear hc hc0 hd hd0
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih (pow_pos hq m), map_pow, h, ← pow_mul, pow_succ, Nat.mul_comm]
      rw [pow_succ, sum_reindex (q ^ m) _ q]
      conv_lhs => rw [hc]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < q ^ m := mem_range.mp hj
      rw [hd j, map_sum, sum_mul, ← Fin.sum_univ_eq_sum_range
        (fun i => (D.si ^ (m + 1)) (if hl : (j + q ^ m * i) / q ^ m < q then
          d ((j + q ^ m * i) % q ^ m) ⟨(j + q ^ m * i) / q ^ m, hl⟩ else 0) * D.y ^ (j + q ^ m * i))]
      refine sum_congr rfl fun i _ => ?_
      have e1 : (j + q ^ m * (i : ℕ)) / q ^ m = i := by
        rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hj', zero_add]
      have e2 : (j + q ^ m * (i : ℕ)) % q ^ m = j := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
      have hi : (j + q ^ m * (i : ℕ)) / q ^ m < q := by rw [e1]; exact i.2
      rw [dif_pos hi]
      have e3 : (⟨(j + q ^ m * (i : ℕ)) / q ^ m, hi⟩ : Fin q) = i := Fin.ext e1
      simp only [e2, e3]
      rw [map_mul, map_pow, hym, pow_succ, RingHom.mul_def, RingHom.comp_apply, mul_assoc, ← pow_mul, ← pow_add,
        add_comm (q ^ m * (i : ℕ)) j]
    · have h0 : (0 : ℕ) / q ^ m < q := by rw [Nat.zero_div]; exact hq
      simp only [dif_pos h0, Nat.zero_mod, Nat.zero_div]
      rw [hd0 0, hc0, Function.iterate_succ_apply']

theorem psi_sum {Q : ℕ} [NeZero Q] (D : PsiSemilinearData.Dat A Q) (c : ℕ → A) :
    PsiSemilinearData.psi D (∑ j ∈ range Q, D.si (c j) * D.y ^ j) = c 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => D.si (c j) * D.y ^ j)]
  unfold PsiSemilinearData.psi
  have : (Equiv.ofBijective _ D.dec).symm (∑ j : Fin Q, D.si (c j) * D.y ^ (j : ℕ)) =
      fun j : Fin Q => c j := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [this]

theorem psi_base {A' : Type} [CommRing A'] {Q : ℕ} [NeZero Q] (D0 : PsiSemilinearData.Dat A q)
    (D2 : PsiSemilinearData.Dat A' Q) (i : A →+* A') (n : ℕ) (hQ : q ^ n = Q)
    (h0 : D0.si D0.y = D0.y ^ q) (hsi : ∀ x, D2.si (i x) = i ((D0.si ^ n) x))
    (hy : i D0.y = D2.y) (a : A) :
    PsiSemilinearData.psi D2 (i a) = i ((PsiSemilinearData.psi D0)^[n] a) := by
  obtain ⟨c, hc, hc0⟩ := exp D0 h0 n a
  subst hQ
  have : i a = ∑ j ∈ range (q ^ n), D2.si (i (c j)) * D2.y ^ j := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hy, hsi]
  rw [this, psi_sum, hc0]

end PsiSumBaseChange
end G
end PadicSections
