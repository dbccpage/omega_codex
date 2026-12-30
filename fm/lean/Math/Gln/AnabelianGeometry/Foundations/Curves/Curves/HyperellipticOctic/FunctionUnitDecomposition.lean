import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PolynomialUnitDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionNormalForm

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem isParameterPowMulUnit_of_not_common_root (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) (h2 : (2 : K) ≠ 0) {P Q : K[X]}
    (hnz : ¬(P.eval a = 0 ∧ Q.eval a = 0)) (hN : aeval C.x P + aeval C.x Q * C.y ≠ 0) :
    isParameterPowMulUnit C a b (aeval C.x P + aeval C.x Q * C.y) := by
  by_cases hv : P.eval a + Q.eval a * b = 0
  swap
  · exact isUnitAtAffinePoint_dec C (isUnitAtAffinePoint_good C hy hv)
  by_cases hb : b = 0
  · subst hb
    have hPa : P.eval a = 0 := by simpa using hv
    have hQa : Q.eval a ≠ 0 := fun e => hnz ⟨hPa, e⟩
    obtain ⟨P3, hP3⟩ := dvd_iff_isRoot.2 hPa
    have hr : f.eval a = 0 := by rw [← hab]; ring
    obtain ⟨hfg, hg⟩ := parameterDecomp_cofactor (hsq rfl) hr
    set g := f /ₘ (X - Polynomial.C a) with hgdef
    have hgu := isUnitAtAffinePoint_aeval C hy (a := a) (b := 0) hg
    have he : C.y ^ 2 = (C.x - algebraMap K F a) * aeval C.x g := by
      have := congrArg (aeval C.x) hfg
      simp only [map_mul, map_sub, aeval_X, aeval_C] at this
      rw [C.eq, this]
    have hW : isUnitAtAffinePoint C a 0 (aeval C.x (g * Q) + aeval C.x P3 * C.y) :=
      isUnitAtAffinePoint_good C hy (by simp [eval_mul]; exact ⟨hg, hQa⟩)
    have hid : aeval C.x P + aeval C.x Q * C.y =
        C.y * (aeval C.x (g * Q) + aeval C.x P3 * C.y) * (aeval C.x g)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hgu.1, hP3]
      simp only [map_mul, map_sub, aeval_X, aeval_C]
      linear_combination (-(aeval C.x P3)) * he
    rw [hid]
    exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_y C hy) (isUnitAtAffinePoint_dec C hW))
      (isUnitAtAffinePoint_dec C (isUnitAtAffinePoint_inv C hgu))
  · have hQa : Q.eval a ≠ 0 := by
      intro e; apply hnz; refine ⟨?_, e⟩; rw [e] at hv; simpa using hv
    have hM : isUnitAtAffinePoint C a b (aeval C.x P + aeval C.x (-Q) * C.y) := by
      refine isUnitAtAffinePoint_good C hy ?_
      rw [eval_neg]
      have : P.eval a + -Q.eval a * b = -(2 * (Q.eval a * b)) := by linear_combination hv
      rw [this, neg_ne_zero]
      exact mul_ne_zero h2 (mul_ne_zero hQa hb)
    have hnm : aeval C.x (P ^ 2 - Q ^ 2 * f) =
        (aeval C.x P + aeval C.x Q * C.y) * (aeval C.x P + aeval C.x (-Q) * C.y) := by
      simp only [map_sub, map_mul, map_pow, map_neg]
      linear_combination (aeval C.x Q) ^ 2 * C.eq
    have hid : aeval C.x P + aeval C.x Q * C.y =
        aeval C.x (P ^ 2 - Q ^ 2 * f) * (aeval C.x P + aeval C.x (-Q) * C.y)⁻¹ := by
      rw [hnm, mul_inv_cancel_right₀ hM.1]
    rw [hid]
    exact isParameterPowMulUnit_mul C hy
      (isParameterPowMulUnit_aeval C hy hab hsq (by rw [hnm]; exact mul_ne_zero hN hM.1))
      (isUnitAtAffinePoint_dec C (isUnitAtAffinePoint_inv C hM))

theorem isParameterPowMulUnit_aeval_add_mul_y (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) (h2 : (2 : K) ≠ 0) {P Q : K[X]}
    (hN : aeval C.x P + aeval C.x Q * C.y ≠ 0) :
    isParameterPowMulUnit C a b (aeval C.x P + aeval C.x Q * C.y) := by
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, zero_add] at hN ⊢
    exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_aeval C hy hab hsq (left_ne_zero_of_mul hN))
      (isParameterPowMulUnit_y C hy)
  by_cases hQ : Q = 0
  · subst hQ
    simp only [map_zero, zero_mul, add_zero] at hN ⊢
    exact isParameterPowMulUnit_aeval C hy hab hsq hN
  set e := min (rootMultiplicity a P) (rootMultiplicity a Q) with he
  obtain ⟨P2, hP2⟩ := (le_rootMultiplicity_iff hP).1 (min_le_left (rootMultiplicity a P)
    (rootMultiplicity a Q))
  obtain ⟨Q2, hQ2⟩ := (le_rootMultiplicity_iff hQ).1 (min_le_right (rootMultiplicity a P)
    (rootMultiplicity a Q))
  have hnz : ¬(P2.eval a = 0 ∧ Q2.eval a = 0) := by
    rintro ⟨h1, h3⟩
    obtain ⟨P4, hP4⟩ := dvd_iff_isRoot.2 h1
    obtain ⟨Q4, hQ4⟩ := dvd_iff_isRoot.2 h3
    have k1 : e + 1 ≤ rootMultiplicity a P :=
      (le_rootMultiplicity_iff hP).2 ⟨P4, hP2.trans (by rw [hP4, he]; ring)⟩
    have k2 : e + 1 ≤ rootMultiplicity a Q :=
      (le_rootMultiplicity_iff hQ).2 ⟨Q4, hQ2.trans (by rw [hQ4, he]; ring)⟩
    omega
  have hid : aeval C.x P + aeval C.x Q * C.y =
      (C.x - algebraMap K F a) ^ e * (aeval C.x P2 + aeval C.x Q2 * C.y) := by
    rw [← he] at hP2 hQ2
    rw [hP2, hQ2]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  rw [hid] at hN ⊢
  exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_pow C hy (dec_xa C hy hab hsq) e)
    (isParameterPowMulUnit_of_not_common_root C hy hab hsq h2 hnz (right_ne_zero_of_mul hN))

theorem isParameterPowMulUnit_of_ne_zero (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) (h2 : (2 : K) ≠ 0) {h : F} (hh : h ≠ 0) :
    isParameterPowMulUnit C a b h := by
  obtain ⟨P, Q, S, hS, rfl⟩ := isLinearInYFraction_of_y_notMem C hy h
  have hN : aeval C.x P + aeval C.x Q * C.y ≠ 0 := by
    intro e; apply hh; rw [e, zero_div]
  rw [div_eq_mul_inv]
  exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_aeval_add_mul_y C hy hab hsq h2 hN)
    (isParameterPowMulUnit_inv C (isParameterPowMulUnit_aeval C hy hab hsq hS))

end K
end PadicSections

end
