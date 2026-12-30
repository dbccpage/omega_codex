import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FunctionConstantSubring {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (k' L : IntermediateField K Ω) : Subring C.F :=
  Subring.closure ((C.FunctionSubfieldOver k' : Set C.F) ∪ algebraMap Ω C.F '' (L : Set Ω))

def ProperIdealLeGenericPlace : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ I : Ideal (FunctionConstantSubring C (k0 K k Ω) ⊤), I ≠ ⊤ →
    ∃ V : C.CurvePlace₂, ¬ C.IsRationalPointOver (k0 K k Ω) V ∧ ∀ c ∈ I, V.1.valuation (c : C.F) < 1

def GeneratedSubringAllConstants : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (D : C.Dv) (n : ℕ) (ε : Fin n → C.F) (x : C.F),
    (∀ (V : C.CurvePlace₂) (τ : C.F), ¬ C.IsRationalPointOver (k0 K k Ω) V → B.IsUnif V τ →
      V.1.valuation x ≤ V.1.valuation τ ^ (-D V) ∧ ∃ i, V.1.valuation (ε i) = V.1.valuation τ ^ (-D V)) →
    ∃ r : Fin n → C.F, (∀ i, r i ∈ FunctionConstantSubring C (k0 K k Ω) ⊤) ∧ x = ∑ i, r i * ε i

namespace PlaceValueUniformizer

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem placeValue_eq_zero_of_valuation_lt_one₂ (C : Cv K Ω) (V : C.CurvePlace₂) (c : C.F) (hc : V.1.valuation c < 1) : C.vl V c = 0 := by
  unfold Cv.vl
  have hex : ∃ a : Ω, V.1.valuation (c - algebraMap Ω C.F a) < 1 := ⟨0, by simpa using hc⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  set a := Classical.choose hex
  by_contra ha
  have hu : V.1.valuation (algebraMap Ω C.F a) = 1 := by
    have h1 : algebraMap Ω C.F a ∈ V.1 := V.2.1 a
    have h2 : (algebraMap Ω C.F a)⁻¹ ∈ V.1 := by
      rw [← map_inv₀]; exact V.2.1 a⁻¹
    have e1 := (V.1.valuation_le_one_iff _).mpr h1
    have e2 := (V.1.valuation_le_one_iff _).mpr h2
    rw [map_inv₀] at e2
    have hne : V.1.valuation (algebraMap Ω C.F a) ≠ 0 := by
      rw [Ne, map_eq_zero, map_eq_zero]; exact ha
    exact le_antisymm e1 ((inv_le_one₀ (zero_lt_iff.mpr hne)).mp e2)
  have : V.1.valuation (algebraMap Ω C.F a) < 1 := by
    have e : algebraMap Ω C.F a = c - (c - algebraMap Ω C.F a) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hs)
  rw [hu] at this
  exact lt_irrefl _ this

theorem unif_ne (C : Cv K Ω) (V : C.CurvePlace₂) (t : C.F) (ht : B.IsUnif V t) : V.1.valuation t ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
    by_contra h; push Not at h; exact V.2.2 (eq_top_iff.mpr (fun a _ => h a))
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ V.1.zero_mem)
  have hv : ¬ V.1.valuation a ≤ 1 := fun h => ha ((V.1.valuation_le_one_iff a).mp h)
  have hv' : 1 < V.1.valuation a := lt_of_not_ge hv
  have hva : V.1.valuation a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha0
  have hinv : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv'
  have hle := ht.2 a⁻¹ hinv
  intro h0
  rw [h0, le_zero_iff, map_inv₀, inv_eq_zero] at hle
  exact hva hle

end PlaceValueUniformizer

end PadicSections.G.Mv
