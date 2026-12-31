import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

def A (χ : MulChar F R) (ψ : AddChar F R) (n : ℕ) : R := ∑ a : Fin n → F, lam χ ψ (mk n a)

theorem lam_mk_pos (χ : MulChar F R) (ψ : AddChar F R) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) :
    lam χ ψ (mk n a) = ψ (-(a ⟨n - 1, by omega⟩)) * χ ((-1) ^ n * a ⟨0, by omega⟩) := by
  unfold lam
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_mk]; omega), natDegree_mk]
  have h1 : (mk n a).coeff (n - 1) = a ⟨n - 1, by omega⟩ := coeff_mk n a ⟨n - 1, by omega⟩
  have h2 : (mk n a).coeff 0 = a ⟨0, by omega⟩ := coeff_mk n a ⟨0, by omega⟩
  rw [h1, h2]

theorem A_zero (χ : MulChar F R) (ψ : AddChar F R) : A χ ψ 0 = 1 := by
  simp [A, mk, lam_one]

theorem A_one (χ : MulChar F R) (ψ : AddChar F R) : A χ ψ 1 = gaussSum χ ψ := by
  unfold A gaussSum
  simp_rw [lam_mk_pos χ ψ le_rfl]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) F).symm]
  rw [← Equiv.sum_comp (Equiv.neg F)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [mul_comm]

theorem A_ge_two [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R) (hψ : ψ ≠ 1) {n : ℕ}
    (hn : 2 ≤ n) : A χ ψ n = 0 := by
  obtain ⟨t0, ht0⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h; push Not at h; exact hψ (by ext t; simpa using h t)
  let j : Fin n := ⟨n - 1, by omega⟩
  have hshift : ∀ a : Fin n → F, lam χ ψ (mk n (a + Pi.single j (-t0))) =
      ψ t0 * lam χ ψ (mk n a) := by
    intro a
    rw [lam_mk_pos χ ψ (by omega), lam_mk_pos χ ψ (by omega)]
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ j := by
      intro h; have := congrArg Fin.val h; simp [j] at this; omega
    simp only [Pi.add_apply, Pi.single_eq_of_ne h0, add_zero]
    rw [show ((⟨n - 1, by omega⟩ : Fin n)) = j from rfl, Pi.single_eq_same, neg_add, neg_neg,
      AddChar.map_add_eq_mul]
    ring
  have hS : A χ ψ n = ψ t0 * A χ ψ n := by
    unfold A
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j (-t0)))]
    exact Finset.sum_congr rfl (fun a _ => hshift a)
  have : (1 - ψ t0) * A χ ψ n = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm ht0))

end HasseDavenportLift
end G
end PadicSections
