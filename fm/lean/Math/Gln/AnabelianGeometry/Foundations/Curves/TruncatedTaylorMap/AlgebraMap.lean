import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.FunctionOfValue

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

def ValueAlgebraTaylorAlgHom (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (hc : C.HasLaurentCoefficients) (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (τ : Fin C.g → C.F)
    (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ) (M : ℕ) (i : Fin C.g) :
    GenericValueAlgebra hGv hp hU hC Q P hP i →ₐ[k0 K k Ω] (MvPolynomial (Fin C.g) Ω ⧸
      Ideal.span (Set.range fun j : Fin C.g => (MvPolynomial.X j : MvPolynomial (Fin C.g) Ω) ^ (M + 1))) where
  toFun := ValueAlgebraTaylorFun hGv hp hU hC hc Q P hP τ hτ M i
  map_one' := by
    have : IsAlgClosed Ω := hU.2.2.1
    rw [valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i 1 1 (C.FunctionSubfieldOver _).one_mem (Q i).1.one_mem
      (by rw [← map_one (algebraMap Ω C.F), PlaceValueLinearity.value_algebraMap₃]; rfl)]
    exact map_one _
  map_mul' b b' := by
    have : IsAlgClosed Ω := hU.2.2.1
    have hs := valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b
    have hs' := valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b'
    have hreg := mem_valuationSubring_genericPoint hGv hp hU hC P hP i
    rw [valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i (b * b') _ ((C.FunctionSubfieldOver _).mul_mem hs.1 hs'.1)
      (mul_mem hs.2.1 hs'.2.1)
      (by rw [PlaceValueLinearity.value_mul₃ C hC.1 (P i) _ _ (hreg _ hs.1) (hreg _ hs'.1), ← hs.2.2, ← hs'.2.2]; rfl),
      valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i b _ hs.1 hs.2.1 hs.2.2,
      valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i b' _ hs'.1 hs'.2.1 hs'.2.2]
    exact map_mul (TruncatedTaylorHomInVariable hc (hτ i).2 M C.g i) (⟨_, hs.2.1⟩ : (Q i).1.toSubring) ⟨_, hs'.2.1⟩
  map_zero' := by
    have : IsAlgClosed Ω := hU.2.2.1
    rw [valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i 0 0 (C.FunctionSubfieldOver _).zero_mem (Q i).1.zero_mem
      (by rw [← map_zero (algebraMap Ω C.F), PlaceValueLinearity.value_algebraMap₃]; rfl)]
    exact map_zero _
  map_add' b b' := by
    have : IsAlgClosed Ω := hU.2.2.1
    have hs := valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b
    have hs' := valueAlgebraRepresentative_spec hGv hp hU hC Q P hP i b'
    have hreg := mem_valuationSubring_genericPoint hGv hp hU hC P hP i
    rw [valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i (b + b') _ ((C.FunctionSubfieldOver _).add_mem hs.1 hs'.1)
      (add_mem hs.2.1 hs'.2.1)
      (by rw [PlaceValueLinearity.value_add₂ C hC.1 (P i) _ _ (hreg _ hs.1) (hreg _ hs'.1), ← hs.2.2, ← hs'.2.2]; rfl),
      valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i b _ hs.1 hs.2.1 hs.2.2,
      valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i b' _ hs'.1 hs'.2.1 hs'.2.2]
    exact map_add (TruncatedTaylorHomInVariable hc (hτ i).2 M C.g i) (⟨_, hs.2.1⟩ : (Q i).1.toSubring) ⟨_, hs'.2.1⟩
  commutes' c := by
    have : IsAlgClosed Ω := hU.2.2.1
    have hcm : algebraMap Ω C.F (c : Ω) ∈ (Q i).1 := (Q i).2.1 _
    rw [valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i _ (algebraMap Ω C.F (c : Ω))
      (Subfield.subset_closure (Or.inr ⟨(c : Ω), c.2, rfl⟩)) hcm
      (by rw [PlaceValueLinearity.value_algebraMap₃]; rfl), truncatedTaylorHomInVariable_algebraMap hc (hτ i).2 M C.g i (c : Ω) hcm]
    rfl

theorem valueAlgebraTaylorAlgHom_apply (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (hc : C.HasLaurentCoefficients) (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (τ : Fin C.g → C.F)
    (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ) (M : ℕ) (i : Fin C.g)
    (b : GenericValueAlgebra hGv hp hU hC Q P hP i) :
    ValueAlgebraTaylorAlgHom hGv hp hU hC hc Q P hP τ hτ M i b = ValueAlgebraTaylorFun hGv hp hU hC hc Q P hP τ hτ M i b := rfl

end

end PadicSections.G
