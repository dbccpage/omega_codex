import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.CoordinateAction
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationKernelField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hD : DerOn L.toSubfield D)
    (hL : IsDerivationLiftToFunctions C L D δ) (h0 : ∀ f ∈ C.F₀, δ f = 0) : IntermediateField K Ω where
  carrier := {a | a ∈ L ∧ D a = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨L.mul_mem ha hb, ?_⟩
    rw [(hD a ha b hb).2.2, ha0, hb0, mul_zero, mul_zero, add_zero]
  one_mem' := ⟨L.one_mem, derivationOn_map_one hD⟩
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨L.add_mem ha hb, ?_⟩
    rw [(hD a ha b hb).2.1, ha0, hb0, add_zero]
  zero_mem' := ⟨L.zero_mem, derOn_map_zero hD⟩
  algebraMap_mem' := by
    intro c
    have hcL : algebraMap K Ω c ∈ L := L.algebraMap_mem c
    refine ⟨hcL, ?_⟩
    have h1 := hL.2 _ hcL
    have hF : algebraMap Ω C.F (algebraMap K Ω c) ∈ C.F₀ := by
      rw [← IsScalarTower.algebraMap_apply]; exact hC.2.2.2.1 c
    rw [h0 _ hF] at h1
    exact (algebraMap Ω C.F).injective (by rw [← h1, map_zero])
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨L.inv_mem ha, ?_⟩
    by_cases h : a = 0
    · rw [h, inv_zero]; exact derOn_map_zero hD
    · have h2 := (hD a ha a⁻¹ (L.inv_mem ha)).2.2
      rw [mul_inv_cancel₀ h, derivationOn_map_one hD, ha0, mul_zero, add_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left h

theorem mem_derivationKernelField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hD : DerOn L.toSubfield D)
    (hL : IsDerivationLiftToFunctions C L D δ) (h0 : ∀ f ∈ C.F₀, δ f = 0) (a : Ω) :
    a ∈ DerivationKernelField C hC L D δ hD hL h0 ↔ a ∈ L ∧ D a = 0 := Iff.rfl

theorem le_span_functionsOver (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (X : C.Dv)
    (hX : X ∈ RationallySpannedDivisors C L) :
    C.RiemannRochProductSpace X ≤ Submodule.span Ω {f | f ∈ C.RiemannRochProductSpace X ∧ f ∈ C.FunctionSubfieldOver L} := by
  have hA : B.LSp (X + C.nInf (C.rX X)) = Submodule.span Ω
      ((B.LSp (X + C.nInf (C.rX X)) : Set C.F) ∩ C.FunctionSubfieldOver L) := hX _
  have hB : B.LSp (-X + C.nInf (3 * (C.g : ℤ) - C.rX X)) = Submodule.span Ω
      ((B.LSp (-X + C.nInf (3 * (C.g : ℤ) - C.rX X)) : Set C.F) ∩ C.FunctionSubfieldOver L) :=
    PadicSections.G.LogDerivInverseDivisor.gl_neg p K k Ω hp hU C hC L X hX _
  have e1 : C.nInf (3 * (C.g : ℤ) - C.rX X) - X = -X + C.nInf (3 * (C.g : ℤ) - C.rX X) := by
    abel
  have hUX : C.RiemannRochProductSpace X = B.LSp (X + C.nInf (C.rX X)) *
      B.LSp (-X + C.nInf (3 * (C.g : ℤ) - C.rX X)) := by
    unfold Cv.RiemannRochProductSpace; rw [e1]
  have hUX2 := hUX
  rw [hA, hB, Submodule.span_mul_span] at hUX2
  conv_lhs => rw [hUX2]
  refine Submodule.span_mono ?_
  rintro x ⟨e, he, e', he', rfl⟩
  refine ⟨?_, mul_mem he.2 he'.2⟩
  rw [hUX]
  exact Submodule.mul_mem_mul he.1 he'.1

end PadicSections.G.Mv
