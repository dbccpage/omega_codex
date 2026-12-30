import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.LocalUnits

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem isUnitAtAffinePoint_aeval (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} {S : K[X]}
    (h : S.eval a ≠ 0) : isUnitAtAffinePoint C a b (aeval C.x S) := by
  have := isUnitAtAffinePoint_good C hy (a := a) (b := b) (P := S) (Q := 0) (by simpa using h)
  simpa using this

theorem parameterDecomp_cofactor {a : K} (hsq : Squarefree f) (hr : f.eval a = 0) :
    (X - Polynomial.C a) * (f /ₘ (X - Polynomial.C a)) = f ∧
      (f /ₘ (X - Polynomial.C a)).eval a ≠ 0 := by
  have hfg := mul_divByMonic_eq_iff_isRoot.2 hr
  refine ⟨hfg, fun hg => ?_⟩
  have hd : (X - Polynomial.C a) ∣ f /ₘ (X - Polynomial.C a) := dvd_iff_isRoot.2 hg
  obtain ⟨r, hr⟩ := hd
  have : (X - Polynomial.C a) * (X - Polynomial.C a) ∣ f :=
    ⟨r, by rw [← hfg, hr]; ring⟩
  exact not_isUnit_X_sub_C a (hsq _ this)

theorem dec_xa (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) : isParameterPowMulUnit C a b (C.x - algebraMap K F a) := by
  by_cases hb : b = 0
  · have hp : affineLocalParameter C a b = C.y := by simp [affineLocalParameter, hb]
    have hr : f.eval a = 0 := by rw [← hab, hb]; ring
    obtain ⟨hfg, hg⟩ := parameterDecomp_cofactor (hsq hb) hr
    have hgu := isUnitAtAffinePoint_aeval C hy (a := a) (b := b) hg
    have he : C.y ^ 2 = (C.x - algebraMap K F a) * aeval C.x (f /ₘ (X - Polynomial.C a)) := by
      have := congrArg (aeval C.x) hfg
      simp only [map_mul, map_sub, aeval_X, aeval_C] at this
      rw [C.eq, this]
    have hx : C.x - algebraMap K F a =
        C.y ^ 2 * (aeval C.x (f /ₘ (X - Polynomial.C a)))⁻¹ := by
      rw [he, mul_inv_cancel_right₀ hgu.1]
    rw [hx]
    have hpar : isParameterPowMulUnit C a b C.y := hp ▸ isParameterPowMulUnit_par C
    exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_pow C hy hpar 2) (isUnitAtAffinePoint_dec C (isUnitAtAffinePoint_inv C hgu))
  · have hp : affineLocalParameter C a b = C.x - algebraMap K F a := by simp [affineLocalParameter, hb]
    exact hp ▸ isParameterPowMulUnit_par C

theorem isParameterPowMulUnit_aeval (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) {S : K[X]} (hS : aeval C.x S ≠ 0) :
    isParameterPowMulUnit C a b (aeval C.x S) := by
  have hS0 : S ≠ 0 := by rintro rfl; exact hS (map_zero _)
  obtain ⟨S1, hS1, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd S hS0 a
  have h1 : S1.eval a ≠ 0 := fun e => hnd (dvd_iff_isRoot.2 e)
  rw [hS1, map_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact isParameterPowMulUnit_mul C hy (isParameterPowMulUnit_pow C hy (dec_xa C hy hab hsq) _)
    (isUnitAtAffinePoint_dec C (isUnitAtAffinePoint_aeval C hy h1))

theorem isParameterPowMulUnit_y (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} :
    isParameterPowMulUnit C a b C.y := by
  by_cases hb : b = 0
  · have hp : affineLocalParameter C a b = C.y := by simp [affineLocalParameter, hb]
    exact hp ▸ isParameterPowMulUnit_par C
  · have := isUnitAtAffinePoint_good C hy (a := a) (b := b) (P := 0) (Q := 1) (by simpa using hb)
    exact isUnitAtAffinePoint_dec C (by simpa using this)

end K
end PadicSections

end
