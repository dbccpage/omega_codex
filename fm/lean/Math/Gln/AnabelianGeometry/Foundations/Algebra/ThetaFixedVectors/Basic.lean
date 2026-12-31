import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.DiscreteValuationQuotient
import Gln.AnabelianGeometry.Foundations.GroupTheory.Words.ProductSplitting

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData)

theorem psi_frobeniusLevel_add (a b : X.A) : psi X.Dt (a + b) = psi X.Dt a + psi X.Dt b := by
  have key : (Equiv.ofBijective _ X.Dt.dec).symm (a + b) =
      (Equiv.ofBijective _ X.Dt.dec).symm a + (Equiv.ofBijective _ X.Dt.dec).symm b := by
    apply (Equiv.ofBijective _ X.Dt.dec).injective
    rw [Equiv.apply_symm_apply]
    have ha := (Equiv.ofBijective _ X.Dt.dec).apply_symm_apply a
    have hb := (Equiv.ofBijective _ X.Dt.dec).apply_symm_apply b
    simp only [Equiv.ofBijective_apply] at ha hb ⊢
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ha, hb]
  unfold psi; rw [key]; rfl

theorem psi_ringHom_comm (φ : X.A →+* X.A) (hy : φ X.Dt.y = X.Dt.y)
    (hs : ∀ a, φ (X.Dt.si a) = X.Dt.si (φ a)) (a : X.A) :
    psi X.Dt (φ a) = φ (psi X.Dt a) := by
  have key : (Equiv.ofBijective _ X.Dt.dec).symm (φ a) =
      fun i => φ ((Equiv.ofBijective _ X.Dt.dec).symm a i) := by
    apply (Equiv.ofBijective _ X.Dt.dec).injective
    rw [Equiv.apply_symm_apply]
    have ha := (Equiv.ofBijective _ X.Dt.dec).apply_symm_apply a
    simp only [Equiv.ofBijective_apply] at ha ⊢
    conv_lhs => rw [← ha]
    simp only [map_sum, map_mul, map_pow, hy, hs]
  unfold psi; rw [key]

theorem psi_iterate_si_iterate_mul (n : ℕ) (b a : X.A) :
    (psi X.Dt)^[n] ((X.Dt.si^[n] b) * a) = b * (psi X.Dt)^[n] a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply (psi X.Dt), Function.iterate_succ_apply' X.Dt.si,
      WordProductSplitting.psi_section_mul, ih, ← Function.iterate_succ_apply (psi X.Dt)]

theorem iterate_psi_add (n : ℕ) (a b : X.A) :
    (psi X.Dt)^[n] (a + b) = (psi X.Dt)^[n] a + (psi X.Dt)^[n] b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      psi_frobeniusLevel_add, ih]

theorem iterate_psi_ringHom_comm (φ : X.A →+* X.A) (hy : φ X.Dt.y = X.Dt.y)
    (hs : ∀ a, φ (X.Dt.si a) = X.Dt.si (φ a)) (n : ℕ) (a : X.A) :
    (psi X.Dt)^[n] (φ a) = φ ((psi X.Dt)^[n] a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, psi_ringHom_comm X φ hy hs, ih]

theorem si_iterate_y_eq_pow (hy : X.Dt.si X.Dt.y = X.Dt.y ^ X.q) (n : ℕ) :
    X.Dt.si^[n] X.Dt.y = X.Dt.y ^ (X.q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, hy, ← pow_mul, pow_succ, mul_comm (X.q ^ n)]

theorem si_iterate_algebraMap_Wk (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
    (n : ℕ) (c : X.Wk) : X.Dt.si^[n] (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, hW]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
