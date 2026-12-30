import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.SpecialDivisorPoint

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem laurentCoeff_smul_add_smul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ)
    (a b : Ω) (f f' : C.F) :
    C.cf V t j (a • f + b • f') = a * C.cf V t j f + b * C.cf V t j f' := by
  have h2 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.1
  have z : C.cf V t j 0 = 0 := by
    have e := h2 j 1 0 0
    simp only [smul_zero, add_zero, one_mul] at e
    linear_combination -e
  have e2 := h2 j b f' 0
  simp only [add_zero] at e2
  rw [h2, e2, z, add_zero]

theorem laurentCoeff_zero_of_Md0 (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) :
    C.cf V t j 0 = 0 := by
  have e := laurentCoeff_smul_add_smul p K k Ω hp hU C hC ht j 0 0 0 0
  simpa using e

theorem sg_ne_zero₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ Z V ≠ 0 := by
  unfold Cv.sg
  exact zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

theorem riemannRochSpace_eq_bot_of_finrank_eq_zero {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {g : ℤ}
    (hg : B.IsGenus Ω F g) (D : B.HDiv Ω F) (h : Module.finrank Ω (B.LSp D) = 0) :
    B.LSp D = ⊥ := by
  have := (hg.1 D).1
  exact Submodule.finrank_eq_zero.1 h

end PadicSections.G.ThetaVarieties
