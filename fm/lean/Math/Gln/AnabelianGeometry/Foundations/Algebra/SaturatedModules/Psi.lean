import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.Saturation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial PsiSemilinearData

variable (X : FrobeniusLevelData)

theorem psi_coordinate_pow_of_lt (i : ℕ) (hi : i < X.q) :
    psi X.Dt (X.Dt.y ^ i) = if i = 0 then 1 else 0 := by
  have key : (Equiv.ofBijective _ X.Dt.dec).symm (X.Dt.y ^ i) =
      Pi.single (⟨i, hi⟩ : Fin X.q) 1 := by
    apply (Equiv.ofBijective _ X.Dt.dec).injective
    rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin X.q)]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  unfold psi
  rw [key]
  by_cases h : i = 0
  · subst h
    simp
  · rw [if_neg h, Pi.single_apply, if_neg]
    intro h2
    apply h
    have := congrArg Fin.val h2
    simp at this
    omega

theorem psi_one_eq_one : psi X.Dt 1 = 1 := by
  have := psi_coordinate_pow_of_lt X 0 (Nat.pos_of_ne_zero (NeZero.ne _))
  simpa using this

theorem psi_y_pow_eq_ite (hX : X.IsFrobeniusLevelData) (j : ℕ) :
    psi X.Dt (X.Dt.y ^ j) = if j % X.q = 0 then X.Dt.y ^ (j / X.q) else 0 := by
  have hq : 0 < X.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : X.Dt.y ^ j = X.Dt.si (X.Dt.y ^ (j / X.q)) * X.Dt.y ^ (j % X.q) := by
    rw [map_pow, frobeniusLift_y X hX, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h1, WordProductSplitting.psi_section_mul, psi_coordinate_pow_of_lt X _ (Nat.mod_lt _ hq)]
  split_ifs <;> simp

theorem psi_algebraMap_mul (hX : X.IsFrobeniusLevelData) (c : X.Wk) (a : X.A) :
    psi X.Dt (algebraMap X.Wk X.A c * a) = algebraMap X.Wk X.A c * psi X.Dt a := by
  conv_lhs => rw [← frobenius_algebraMap_of_isFrobeniusLevelData X hX c]
  exact WordProductSplitting.psi_section_mul _ _ _

theorem exists_psi_evalAtCoordinate_eq (hX : X.IsFrobeniusLevelData) (P : Polynomial X.Wk) : ∃ Q, psi X.Dt (X.EvalAtCoordinate P) = X.EvalAtCoordinate Q := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨P' + Q', by rw [Dy_map_add, psi_frobeniusLevel_add, hP', hQ', Dy_map_add]⟩
  | monomial j c =>
    have h1 : X.EvalAtCoordinate (monomial j c) = algebraMap X.Wk X.A c * X.Dt.y ^ j := by
      rw [← C_mul_X_pow_eq_monomial, Dy_map_mul, Dy_C_eq_algebraMap, Dy_map_pow,
        Dy_X_eq_y]
    rw [h1, psi_algebraMap_mul X hX, psi_y_pow_eq_ite X hX]
    split_ifs
    · exact ⟨monomial (j / X.q) c, by
        rw [← C_mul_X_pow_eq_monomial, Dy_map_mul, Dy_C_eq_algebraMap, Dy_map_pow,
          Dy_X_eq_y]⟩
    · exact ⟨0, by simp [EvalAtCoordinate]⟩

theorem poly_iter (hX : X.IsFrobeniusLevelData) (N : ℕ) (P : Polynomial X.Wk) :
    ∃ Q, (psi X.Dt)^[N] (X.EvalAtCoordinate P) = X.EvalAtCoordinate Q := by
  induction N generalizing P with
  | zero => exact ⟨P, rfl⟩
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := exists_psi_evalAtCoordinate_eq X hX P
    rw [Function.iterate_succ_apply, hQ]
    exact ih Q

end FrobeniusLevelData
end Hzk
end G
end PadicSections
