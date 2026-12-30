import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.CompositePlace
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.ImplicitDifferentiation

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Finset

def SeparablePolynomialRelation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω), (∀ n ∈ S, c n ∈ k0 K k Ω) ∧
    ∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * g ^ n.2 = 0 ∧
    ∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * ((n.2 : C.F) * g ^ (n.2 - 1)) ≠ 0

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem value_pow_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) (n : ℕ) : C.vl V (f ^ n) = C.vl V f ^ n := by
  induction n with
  | zero => simpa using Cv.placeValue_one₂ V
  | succ n ih => rw [pow_succ, value_mul_of_mem C hcj hun V (pow_mem hf n) hf, ih, pow_succ]

theorem value_sum_of_mem {ι : Type} (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t)
    (V : C.CurvePlace₂) (S : Finset ι) (F : ι → C.F) (hF : ∀ i ∈ S, F i ∈ V.1) :
    C.vl V (∑ i ∈ S, F i) = ∑ i ∈ S, C.vl V (F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (show C.vl V (algebraMap Ω C.F 0) = 0 from value_algebraMap₂ C V 0)
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, value_add_of_mem C hcj hun V (hF a (mem_insert_self a S))
      (sum_mem fun i hi => hF i (mem_insert_of_mem hi)), ih fun i hi => hF i (mem_insert_of_mem hi)]

theorem value_natCast (C : Cv K Ω) (V : C.CurvePlace₂) (n : ℕ) : C.vl V (n : C.F) = n := by
  have : (n : C.F) = algebraMap Ω C.F n := by simp
  rw [this, value_algebraMap₂]

theorem value_monomial₂ (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {t g : C.F} (ht : t ∈ V.1) (hg : g ∈ V.1) (c : Ω) (a b : ℕ) :
    C.vl V (algebraMap Ω C.F c * t ^ a * g ^ b) = c * C.vl V t ^ a * C.vl V g ^ b := by
  have hc : algebraMap Ω C.F c ∈ V.1 := V.2.1 c
  rw [value_mul_of_mem C hcj hun V (mul_mem hc (pow_mem ht a)) (pow_mem hg b),
    value_mul_of_mem C hcj hun V hc (pow_mem ht a), value_algebraMap₂, value_pow_of_mem C hcj hun V ht,
    value_pow_of_mem C hcj hun V hg]

theorem value_inv_of_ne_zero (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) (h0 : C.vl V f ≠ 0) : f⁻¹ ∈ V.1 ∧ C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  have hf0 : f ≠ 0 := by rintro rfl; apply h0; simpa using value_algebraMap₂ C V 0
  have hs := valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf
  have hv : V.1.valuation f = 1 := by
    have hc := Cv.curve_valuation_algebraMap_eq_one V h0
    have e : V.1.valuation f =
        V.1.valuation ((f - algebraMap Ω C.F (C.vl V f)) + algebraMap Ω C.F (C.vl V f)) := by
      rw [sub_add_cancel]
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hs), hc]
  have hi : f⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hv, inv_one]
  refine ⟨hi, ?_⟩
  have hm := value_mul_of_mem C hcj hun V hf hi
  rw [mul_inv_cancel₀ hf0, Cv.placeValue_one₂] at hm
  exact (eq_inv_of_mul_eq_one_right hm.symm)

end

end PadicSections.G
