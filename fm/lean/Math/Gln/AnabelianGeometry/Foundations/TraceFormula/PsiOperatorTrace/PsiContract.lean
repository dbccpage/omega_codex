import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial PadicSections.G.StableImageTrace PadicSections.G.PsiSemilinearData

variable {R : Type} [CommRing R] {Y : Finset R} {Q : ℕ} [NeZero Q]

omit [NeZero Q] in
theorem sigma_algebraMap_eq_algebraMap_expand (D : Dat (A0 R Y) Q) (hsy : D.si (yA R Y) = yA R Y ^ Q)
    (hsc : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (g : R[X]) : D.si (algebraMap R[X] (A0 R Y) g) = algebraMap R[X] (A0 R Y) (expand R Q g) := by
  have : D.si.comp (algebraMap R[X] (A0 R Y)) =
      (algebraMap R[X] (A0 R Y)).comp (expand R Q).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r; simp [hsc]
    · simpa using hsy
  exact congrArg (fun φ : R[X] →+* A0 R Y => φ g) this

theorem psi_add (D : Dat (A0 R Y) Q) (a a' : A0 R Y) : psi D (a + a') = psi D a + psi D a' :=
  (PadicSections.G.SemilinearSection.semi_holds _ Q D a a' 0).1

theorem psi_sigma_mul_eq_mul_psi (D : Dat (A0 R Y) Q) (a b : A0 R Y) : psi D (D.si b * a) = b * psi D a :=
  (PadicSections.G.SemilinearSection.semi_holds _ Q D a a b).2

theorem psi_y_pow (D : Dat (A0 R Y) Q) (i : ℕ) (hi : i < Q) :
    psi D (D.y ^ i) = if i = 0 then 1 else 0 := by
  classical
  set e := Equiv.ofBijective _ D.dec
  have h : e (Pi.single (⟨i, hi⟩ : Fin Q) 1) = D.y ^ i := by
    show ∑ j, D.si ((Pi.single (⟨i, hi⟩ : Fin Q) (1 : A0 R Y) : Fin Q → A0 R Y) j) * D.y ^ (j : ℕ) = D.y ^ i
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin Q)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  show e.symm (D.y ^ i) _ = _
  rw [← h, Equiv.symm_apply_apply]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [if_neg h0, Pi.single_apply, if_neg]
    intro h'; exact h0 (congrArg Fin.val h').symm

theorem psi_poly (D : Dat (A0 R Y) Q) (hsy : D.si (yA R Y) = yA R Y ^ Q)
    (hsc : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (hy : D.y = yA R Y) (g : R[X]) :
    psi D (algebraMap R[X] (A0 R Y) g) = algebraMap R[X] (A0 R Y) (contract Q g) := by
  have hQ : Q ≠ 0 := NeZero.ne Q
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    have : contract Q (f + g) = contract Q f + contract Q g := by
      ext n; simp [coeff_contract hQ]
    rw [map_add, psi_add, hf, hg, this, map_add]
  | monomial m c =>
    have hm : (monomial m c : R[X]) = expand R Q (C c * X ^ (m / Q)) * X ^ (m % Q) := by
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_assoc, ← pow_add,
        Nat.div_add_mod, C_mul_X_pow_eq_monomial]
    rw [hm, map_mul, ← sigma_algebraMap_eq_algebraMap_expand D hsy hsc, map_pow, show (algebraMap R[X] (A0 R Y)) X = D.y from hy.symm, psi_sigma_mul_eq_mul_psi, psi_y_pow D _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hQ))]
    have hc : contract Q (expand R Q (C c * X ^ (m / Q)) * X ^ (m % Q)) =
        if m % Q = 0 then C c * X ^ (m / Q) else 0 := by
      rw [← hm]
      ext n
      rw [coeff_contract hQ, coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [coeff_C_mul_X_pow, if_pos]; rw [h1, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hQ)]
      · exfalso; apply h2; rw [h1]; simp
      · rw [coeff_C_mul_X_pow, if_neg]; intro hn; apply h1
        rw [hn]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)).symm
      · simp
    rw [hc]
    split_ifs <;> simp

end PsiOnFractions
end G
end PadicSections
