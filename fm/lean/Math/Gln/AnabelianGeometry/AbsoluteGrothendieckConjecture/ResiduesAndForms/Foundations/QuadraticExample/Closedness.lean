import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.ResidueIdentity
import Mathlib.RingTheory.Derivation.Basic

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
noncomputable section

section QuarticDerivation
variable {E : Type*} [Field E]

@[simp] theorem derivation_ofNat_eq_zero (D : Derivation ℤ E E) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n : E)) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D.map_natCast n

def quarticDeriv (z : E) : E := 4 * z ^ 3 - 30 * z ^ 2 + 70 * z - 50

theorem derivation_quarticOneToFour (D : Derivation ℤ E E) (z : E) : D (quarticOneToFour z) = quarticDeriv z * D z := by
  have : quarticOneToFour z = z ^ 4 - 10 * z ^ 3 + 35 * z ^ 2 - 50 * z + 24 := by unfold quarticOneToFour; ring
  rw [this]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, derivation_ofNat_eq_zero, quarticDeriv]
  push_cast
  ring

theorem derivation_multiplierFun (D : Derivation ℤ E E) (T1 T2 z : E) (hP : quarticOneToFour z ≠ 0)
    (hg : quadraticDeriv T1 T2 z ≠ 0) (k : ℕ) :
    D (multiplierFun T1 T2 z * z ^ k) =
      -6 * ((k * z ^ (k - 1) * D z) * (quarticOneToFour z * quadraticDeriv T1 T2 z) -
        z ^ k * (quarticDeriv z * D z * quadraticDeriv T1 T2 z +
          quarticOneToFour z * (D T1 + 2 * (D T2 * z + T2 * D z)))) / (quarticOneToFour z * quadraticDeriv T1 T2 z) ^ 2 := by
  have e : multiplierFun T1 T2 z * z ^ k = (-6 * z ^ k) / (quarticOneToFour z * quadraticDeriv T1 T2 z) := by
    unfold multiplierFun; ring
  have eg : D (quadraticDeriv T1 T2 z) = D T1 + 2 * (D T2 * z + T2 * D z) := by
    unfold quadraticDeriv
    simp only [map_add, Derivation.leibniz, smul_eq_mul, derivation_ofNat_eq_zero]
    ring
  rw [e, Derivation.leibniz_div]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_neg, derivation_ofNat_eq_zero, eg, derivation_quarticOneToFour,
    smul_eq_mul, nsmul_eq_mul, neg_zero, mul_zero, add_zero]
  have hA : quarticOneToFour z * quadraticDeriv T1 T2 z ≠ 0 := mul_ne_zero hP hg
  field_simp
  ring

variable (D : Fin (2 + 1) → Derivation ℤ E E) (T : Fin (2 + 1) → E)
  (hT : ∀ j l, D j (T l) = if l = j then 1 else 0) (z : E)
  (hq : T 0 + T 1 * z + T 2 * z ^ 2 = 0) (hg : quadraticDeriv (T 1) (T 2) z ≠ 0)
include hT hq hg

theorem derivation_quadraticRoot_eq (i : Fin (2 + 1)) : D i z = -z ^ (i : ℕ) / quadraticDeriv (T 1) (T 2) z := by
  have h := congrArg (D i) hq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hT, smul_eq_mul, map_zero,
    nsmul_eq_mul] at h
  rw [eq_div_iff hg]
  unfold quadraticDeriv
  fin_cases i <;> simp at h ⊢ <;> linear_combination h

theorem derivation_root_pow_mul_pow_symm (i j k : Fin (2 + 1)) :
    D i (z ^ (j : ℕ)) * z ^ (k : ℕ) = D k (z ^ (j : ℕ)) * z ^ (i : ℕ) := by
  rw [Derivation.leibniz_pow, Derivation.leibniz_pow, derivation_quadraticRoot_eq D T hT z hq hg,
    derivation_quadraticRoot_eq D T hT z hq hg]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem derivation_multiplierFun_mul_pow_symm (hP : quarticOneToFour z ≠ 0) (i k : Fin (2 + 1)) :
    D i (multiplierFun (T 1) (T 2) z * z ^ (k : ℕ)) = D k (multiplierFun (T 1) (T 2) z * z ^ (i : ℕ)) := by
  rw [derivation_multiplierFun _ _ _ _ hP hg, derivation_multiplierFun _ _ _ _ hP hg, derivation_quadraticRoot_eq D T hT z hq hg,
    derivation_quadraticRoot_eq D T hT z hq hg, hT, hT, hT, hT]
  generalize quadraticDeriv (T 1) (T 2) z = G at hg ⊢
  generalize quarticDeriv z = Q
  generalize quarticOneToFour z = P at hP ⊢
  fin_cases i <;> fin_cases k <;> simp <;> field_simp <;> ring

end QuarticDerivation
end
end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
