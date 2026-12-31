import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.PairingRationality
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.RegularResidues
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AdmissibilitySpreads : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω), k0 K k Ω ≤ E → ∀ Y : C.Dv, Y ∈ RationallySpannedDivisors C E →
  ∀ T : Finset C.CurvePlace₂, (∀ V ∈ T, C.IsRationalPointOver (k0 K k Ω) V) →
  ∀ (s₀ : Sp Ω) (u₀ : ValuationSubring C.F) (rd₀ : u₀ →+* C.F) (rp₀ : C.CurvePlace₂ → C.CurvePlace₂),
    s₀.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₀ u₀ rd₀ rp₀ → (∀ x ∈ Y.support, rp₀ x ∉ T) →
  ∃ S : Finset Ω, (∀ a ∈ S, a ∈ E ∧ a ∈ s₀.w) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ a ∈ S, a ∈ s.w) →
      ∀ x ∈ Y.support, rp x ∉ T

def PrincipalDivisorsRational : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω) (f : C.F) (D : C.Dv), f ∈ C.FunctionSubfieldOver E → f ≠ 0 →
    B.IsDivOf Ω C.F f D → D ∈ RationallySpannedDivisors C E

def RegularAtNonrationalPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V : C.CurvePlace₂, ¬ C.IsRationalPointOver (k0 K k Ω) V → ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ V.1

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem add_mem_rationallySpannedDivisors (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (X X' : C.Dv) (hX : X ∈ RationallySpannedDivisors C L) (hX' : X' ∈ RationallySpannedDivisors C L) :
    X + X' ∈ RationallySpannedDivisors C L := by
  obtain ⟨G, hG, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC L
  exact (hG _).1 (add_mem ((hG X).2 hX) ((hG X').2 hX'))

theorem value_not_integral_of_pole_at_reduction (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    (P : C'.CurvePlace₂) (hPg : C'.IsGenericPointOver (k0 K k Ω) P) (s : Sp Ω) (u' : ValuationSubring C'.F)
    (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂) (hR' : C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp') (U : C'.CurvePlace₂)
    (hPU : rp' P = U) (θ : C'.F) (hθL : θ ∈ C'.FunctionSubfieldOver (k0 K k Ω)) (hpole : θ ∉ U.1) :
    C'.vl P θ ∉ s.w := by
  intro hmem
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF := hC'.1
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hPg
  have hθ0 : θ ≠ 0 := by rintro h0; exact hpole (h0 ▸ zero_mem _)
  set g := θ⁻¹ with hg
  have hgL : g ∈ C'.FunctionSubfieldOver (k0 K k Ω) := inv_mem hθL
  have hvθ : 1 < U.1.valuation θ := by
    by_contra h; exact hpole ((ValuationSubring.valuation_le_one_iff _ _).1 (not_lt.1 h))
  have hvg : U.1.valuation g < 1 := by
    rw [hg, map_inv₀]; exact inv_lt_one_of_one_lt₀ hvθ
  have hgU : g ∈ U.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hvg.le
  have hvlU : C'.vl U g = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' U g 0 (by simpa using hvg)
  obtain ⟨hgu, hrdg⟩ := hR'.2.2.2.1 g hgL
  obtain ⟨-, hTo⟩ := hR'.2.2.2.2.2.2.2.1 ⟨g, hgu⟩ U (fun x hx =>
    (hR'.2.2.2.2.2.1 x g hgL (by rw [hx]; exact hgU)).1)
  obtain ⟨hgw, hρ⟩ := hTo P hPU
  simp only [hrdg, hvlU] at hρ
  have hprod : C'.vl P θ * C'.vl P g = 1 := by
    rw [← PlaceValueLinearity.value_mul₃ C' hF P θ g (hreg _ hθL) (hreg _ hgL), hg, mul_inv_cancel₀ hθ0,
      ← map_one (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃]
  have h1 : (⟨C'.vl P θ, hmem⟩ : s.w) * ⟨C'.vl P g, hgw⟩ = 1 := Subtype.ext hprod
  have h2 := congrArg s.ρ h1
  rw [map_mul, map_one, hρ, mul_zero] at h2
  exact zero_ne_one h2

theorem finite_poles_of_function (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (φ : C.F) :
    {U : C.CurvePlace₂ | φ ∉ U.1}.Finite := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  by_cases h0 : φ = 0
  · simp [h0]
  obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 h0
  refine D.support.finite_toSet.subset fun U hU => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hz
  apply hU
  apply (ValuationSubring.valuation_le_one_iff _ _).1
  rw [hD U (un C U) (isUnif_chosen_uniformizer hC.1 U), hz, zpow_zero]

end L

end PadicSections.G.Mv
