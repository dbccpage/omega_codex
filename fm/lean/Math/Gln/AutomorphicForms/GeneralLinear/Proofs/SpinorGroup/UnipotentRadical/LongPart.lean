import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.Anticommutation

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

def LongRootProduct (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : SpinorMatrix R n := (l.map fun α => 1 + x α • (eM R α.1.1 * eM R α.1.2)).prod

theorem unipotentMatrix_eq_mul_longRootProduct (x : RadicalRoot d n → R) : nM x = (1 + lc (eM R) (sh x) * pM R n) * LongRootProduct x Finset.univ.toList := rfl

theorem commute_longRootProduct (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) (A : SpinorMatrix R n) (hA : ∀ j l, Commute (eM R j * eM R l) A) :
    Commute (LongRootProduct x l) A := by
  unfold LongRootProduct
  apply Commute.list_prod_left
  intro z hz
  obtain ⟨α, -, rfl⟩ := List.mem_map.1 hz
  exact (Commute.one_left _).add_left ((hA _ _).smul_left _)

section
variable (H : Rel R n)
include H

theorem q_e (j l : Fin n) (u : Fin n → R) : Commute (eM R j * eM R l) (lc (eM R) u) := by
  show eM R j * eM R l * lc (eM R) u = lc (eM R) u * (eM R j * eM R l)
  rw [mul_assoc, e_lc H, mul_neg, ← mul_assoc, e_lc H, neg_mul, neg_neg, mul_assoc]
theorem q_e1 (j l m : Fin n) : Commute (eM R j * eM R l) (eM R m) := by
  have := q_e H j l (Pi.single m 1)
  rwa [lc_single] at this
theorem q_p (j l : Fin n) : Commute (eM R j * eM R l) (pM R n) := by
  show eM R j * eM R l * pM R n = pM R n * (eM R j * eM R l)
  rw [← mul_assoc (pM R n), (H.pm.2 j).1, neg_mul, mul_assoc (eM R j) (pM R n), (H.pm.2 l).1, mul_neg, neg_neg, mul_assoc]

theorem f_q (y : Fin n → R) (c : R) (j l : Fin n) : lc (fM R) y * (1 + c • (eM R j * eM R l)) =
    (1 + c • (eM R j * eM R l)) * (lc (fM R) y + c • (y j • eM R l - y l • eM R j)) := by
  have h1 := f_e H y j
  have h2 := f_e H y l
  have h3 := (H.ee l l).2
  have h4 := (H.ee j j).2
  have h5 : eM R l * eM R j = -(eM R j * eM R l) := eq_neg_of_add_eq_zero_left (H.ee l j).1
  generalize lc (fM R) y = φ at *
  generalize eM R j = ej at *
  generalize eM R l = el at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) c • (h1 * el) - c • (ej * h2) - (c * c * y j) • (ej * h3) + (c * c * y l) • (ej * h5) - (c * c * y l) • (h4 * el)

theorem linearCombination_fM_mul_longRootProduct (x : RadicalRoot d n → R) (y : Fin n → R) (l : List (RadicalRoot d n)) : lc (fM R) y * LongRootProduct x l =
    LongRootProduct x l * (lc (fM R) y + (l.map fun α => x α • (y α.1.1 • eM R α.1.2 - y α.1.2 • eM R α.1.1)).sum) := by
  induction l with
  | nil => simp [LongRootProduct]
  | cons a l ih =>
    have e1 : LongRootProduct x (a :: l) = (1 + x a • (eM R a.1.1 * eM R a.1.2)) * LongRootProduct x l := by simp [LongRootProduct]
    have hc : (x a • (y a.1.1 • eM R a.1.2 - y a.1.2 • eM R a.1.1)) * LongRootProduct x l =
        LongRootProduct x l * (x a • (y a.1.1 • eM R a.1.2 - y a.1.2 • eM R a.1.1)) := by
      have h := fun m => commute_longRootProduct x l (eM R m) fun j l => q_e1 H j l m
      exact ((((h _).smul_right _).sub_right ((h _).smul_right _)).smul_right _).eq.symm
    have h0 := f_q H y (x a) a.1.1 a.1.2
    rw [e1, List.map_cons, List.sum_cons]
    generalize (x a • (y a.1.1 • eM R a.1.2 - y a.1.2 • eM R a.1.1)) = G at *
    generalize (1 + x a • (eM R a.1.1 * eM R a.1.2)) = F at *
    generalize LongRootProduct x l = Q at *
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h0 * Q + F * ih + F * hc

theorem lc_fM_mul_one_add_lc_eM_mul_pM (y s : Fin n → R) : lc (fM R) y * (1 + lc (eM R) s * pM R n) = (1 + lc (eM R) s * pM R n) *
    (lc (fM R) y + (y ⬝ᵥ s) • pM R n - (y ⬝ᵥ s) • lc (eM R) s) := by
  have h1 := f_lc H y s
  have h2 := p_f H y
  have h3 := p_e H s
  have h4 := lc_sq H s
  have h5 := H.pm.1
  generalize lc (fM R) y = φ at *
  generalize lc (eM R) s = a at *
  generalize pM R n = ε at *
  generalize y ⬝ᵥ s = c at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h1 * ε - a * h2 - c • (a * h5) + c • (a * h3) - c • (h4 * ε)

theorem pM_mul_one_add_lc_eM_mul_pM (s : Fin n → R) : pM R n * (1 + lc (eM R) s * pM R n) = (1 + lc (eM R) s * pM R n) *
    (pM R n - (2 : R) • lc (eM R) s) := by
  have h3 := p_e H s
  have h4 := lc_sq H s
  have h5 := H.pm.1
  generalize lc (eM R) s = a at *
  generalize pM R n = ε at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h3 * ε - (2 : R) • (a * h5) + (2 : R) • (a * h3) - (2 : R) • (h4 * ε)

theorem lc_eM_commute_one_add_lc_eM_mul_pM (u s : Fin n → R) : lc (eM R) u * (1 + lc (eM R) s * pM R n) = (1 + lc (eM R) s * pM R n) * lc (eM R) u := by
  have h1 := lc_lc H u s
  have h2 := p_e H u
  generalize lc (eM R) s = a at *
  generalize lc (eM R) u = E at *
  generalize pM R n = ε at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h1 * ε - a * h2
end

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
