import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hc : C.HasLaurentCoefficients)
  {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)

theorem truncatedTaylorHomInVariable_algebraMap (M g : ℕ) (i0 : Fin g) (c : Ω) (hcm : algebraMap Ω C.F c ∈ V.1) :
    TruncatedTaylorHomInVariable hc ht M g i0 ⟨algebraMap Ω C.F c, hcm⟩ = algebraMap Ω _ c := by
  obtain ⟨q, hq, -⟩ := truncatedTaylorHomInVariable_const hc ht M g i0 ⟨algebraMap Ω C.F c, hcm⟩
  simp only [TruncatedTaylorHomInVariable, OnePointTruncatedTaylorHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hT : TaylorPolynomialAtPlace (V := V) (t := t) M (algebraMap Ω C.F c) = Polynomial.C c := by
    ext d
    rw [coeff_taylorPolynomialAtPlace, Polynomial.coeff_C]
    have h1 : algebraMap Ω C.F c = c • t ^ 0 := by rw [pow_zero, Algebra.smul_def, mul_one]
    have h2 := (LaurentCoeffAsLinearMap hc ht (-(d : ℤ))).map_smul c (t ^ 0)
    simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h2
    rw [h1, h2, laurentCoeff_uniformizer_pow hc ht]
    split_ifs <;> first | (exfalso; omega) | simp
  rw [hT, Polynomial.aeval_C]
  rfl

end


section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem mem_genericValueAlgebra_iff (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g) (a : Ω) :
    a ∈ GenericValueAlgebra hGv hp hU hC Q P hP i ↔
      ∃ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (Q i).1 ∧ a = C.vl (P i) f := Iff.rfl

def ValueAlgebraRepresentative (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g)
    (b : GenericValueAlgebra hGv hp hU hC Q P hP i) : C.F :=
  Classical.choose ((mem_genericValueAlgebra_iff hGv hp hU hC Q P hP i b).1 b.2)

theorem valueAlgebraRepresentative_spec (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g)
    (b : GenericValueAlgebra hGv hp hU hC Q P hP i) :
    ValueAlgebraRepresentative hGv hp hU hC Q P hP i b ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ ValueAlgebraRepresentative hGv hp hU hC Q P hP i b ∈ (Q i).1 ∧
      (b : Ω) = C.vl (P i) (ValueAlgebraRepresentative hGv hp hU hC Q P hP i b) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec ((mem_genericValueAlgebra_iff hGv hp hU hC Q P hP i b).1 b.2)
  exact ⟨h1, h2⟩

def ValueAlgebraTaylorFun (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (hc : C.HasLaurentCoefficients) (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (τ : Fin C.g → C.F)
    (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ) (M : ℕ) (i : Fin C.g)
    (b : GenericValueAlgebra hGv hp hU hC Q P hP i) :
    MvPolynomial (Fin C.g) Ω ⧸
      Ideal.span (Set.range fun j : Fin C.g => (MvPolynomial.X j : MvPolynomial (Fin C.g) Ω) ^ (M + 1)) :=
  TruncatedTaylorHomInVariable hc (hτ i).2 M C.g i ⟨_, (valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b).2.1⟩

theorem valueAlgebraTaylorFun_eq (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (hc : C.HasLaurentCoefficients) (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (τ : Fin C.g → C.F)
    (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ) (M : ℕ) (i : Fin C.g)
    (b : GenericValueAlgebra hGv hp hU hC Q P hP i) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (hfQ : f ∈ (Q i).1) (h : (b : Ω) = C.vl (P i) f) :
    ValueAlgebraTaylorFun hGv hp hU hC hc Q P hP τ hτ M i b = TruncatedTaylorHomInVariable hc (hτ i).2 M C.g i ⟨f, hfQ⟩ := by
  have hs := valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b
  have he : ValueAlgebraRepresentative hGv hp hU hC Q P hP i b = f :=
    eq_of_value_genericPoint_eq hGv hp hU hC P hP i _ f hs.1 hf (hs.2.2.symm.trans h)
  unfold ValueAlgebraTaylorFun
  congr 1
  exact Subtype.ext he

end

end PadicSections.G
