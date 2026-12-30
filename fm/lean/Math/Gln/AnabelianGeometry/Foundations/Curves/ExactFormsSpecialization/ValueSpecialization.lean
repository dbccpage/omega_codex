import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.AlgebraicIndependence
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.RootSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientRegular

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def HasJacobianThetaData (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (C : Cv K Ω) : Prop :=
  ∃ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i ∧ T.IsThetaVariety p k C.g

theorem placeValue_specializesTo_reducedPoint {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (s : Sp Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (hj8 : ∀ V W : C.CurvePlace₂, rp V = W → ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ W.1 → f ∈ V.1 ∧ s.SpecializesTo₂ (C.vl V f) (C.vl W f))
    (j : Fin C.g) (f : C.F) (hfp : f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hw : C.vl (P j) f ∈ s.w) :
    f ∈ (rp (P j)).1 ∧ s.SpecializesTo₂ (C.vl (P j) f) (C.vl (rp (P j)) f) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hreg : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ (P j).1 := by
    intro g hg
    have h1 := (((hGv p K k Ω hp hU C hC _).2 (P j)).1).mp (hP j)
    exact h1 g (functionsOver_le_of_le C le_sup_left hg)
  have hfP : f ∈ (P j).1 := by
    have := hreg _ hfp
    rw [← (P j).1.valuation_le_one_iff] at this ⊢
    rw [map_pow] at this
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp this
  have hvp : C.vl (P j) (f ^ p) = C.vl (P j) f ^ p := placeValue_pow_char hF (P j) f hfP
  have hwp : C.vl (P j) (f ^ p) ∈ s.w := by rw [hvp]; exact pow_mem hw p
  have hreg' : f ^ p ∈ (rp (P j)).1 := by
    by_contra hno
    have hf0 : f ^ p ≠ 0 := fun h0 => hno (by rw [h0]; exact zero_mem _)
    have hv : 1 < (rp (P j)).1.valuation (f ^ p) := by
      rw [← not_le, (rp (P j)).1.valuation_le_one_iff]; exact hno
    set g := (f ^ p)⁻¹ with hg
    have hgv : (rp (P j)).1.valuation g < 1 := by
      rw [hg, map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
    have hgFL : g ∈ C.FunctionSubfieldOver (k0 K k Ω) := (C.FunctionSubfieldOver _).inv_mem hfp
    have hgmem : g ∈ (rp (P j)).1 := ((rp (P j)).1.valuation_le_one_iff _).1 hgv.le
    obtain ⟨-, hto⟩ := hj8 (P j) _ rfl g hgFL hgmem
    rw [value_eq_zero_of_valuation_lt_one₂ _ g hgv] at hto
    have hprod : C.vl (P j) g * C.vl (P j) (f ^ p) = 1 := by
      rw [← PlaceValueLinearity.value_mul₃ C hF (P j) _ _ (hreg _ hgFL) (hreg _ hfp), hg, inv_mul_cancel₀ hf0,
        ← map_one (algebraMap Ω C.F), PlaceValueLinearity.value_algebraMap₃]
    obtain ⟨hgw, hρg⟩ := hto
    have h1 : (⟨C.vl (P j) g, hgw⟩ : s.w) * ⟨C.vl (P j) (f ^ p), hwp⟩ = 1 := Subtype.ext hprod
    have := congrArg s.ρ h1
    rw [map_mul, hρg, zero_mul, map_one] at this
    exact zero_ne_one this
  have hf' : f ∈ (rp (P j)).1 := by
    rw [← (rp (P j)).1.valuation_le_one_iff] at hreg' ⊢
    rw [map_pow] at hreg'
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp hreg'
  obtain ⟨-, hto⟩ := hj8 (P j) _ rfl _ hfp hreg'
  rw [hvp, placeValue_pow_char hF _ f hf'] at hto
  exact ⟨hf', specializesTo_of_pow_char s _ _ hto⟩

end PadicSections.G
