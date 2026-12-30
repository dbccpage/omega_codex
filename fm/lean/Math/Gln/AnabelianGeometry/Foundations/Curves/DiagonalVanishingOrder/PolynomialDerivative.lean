import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.InverseValue

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Finset

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem functionsOver_mono₃ (C : Cv K Ω) {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem value_monomial_natCast_mul_right (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {t g : C.F} (ht : t ∈ V.1) (hg : g ∈ V.1) (c : Ω) (a b m : ℕ) :
    C.vl V (algebraMap Ω C.F c * t ^ a * ((m : C.F) * g ^ b)) = c * C.vl V t ^ a * ((m : Ω) * C.vl V g ^ b) := by
  have hc : algebraMap Ω C.F c ∈ V.1 := V.2.1 c
  have hm : (m : C.F) ∈ V.1 := natCast_mem _ m
  rw [value_mul_of_mem C hcj hun V (mul_mem hc (pow_mem ht a)) (mul_mem hm (pow_mem hg b)),
    value_mul_of_mem C hcj hun V hc (pow_mem ht a), value_mul_of_mem C hcj hun V hm (pow_mem hg b),
    value_algebraMap₂, value_pow_of_mem C hcj hun V ht, value_pow_of_mem C hcj hun V hg, value_natCast]

theorem value_monomial_natCast_mul_left (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {t g : C.F} (ht : t ∈ V.1) (hg : g ∈ V.1) (c : Ω) (a b m : ℕ) :
    C.vl V (algebraMap Ω C.F c * ((m : C.F) * t ^ a) * g ^ b) = c * ((m : Ω) * C.vl V t ^ a) * C.vl V g ^ b := by
  have hc : algebraMap Ω C.F c ∈ V.1 := V.2.1 c
  have hm : (m : C.F) ∈ V.1 := natCast_mem _ m
  rw [value_mul_of_mem C hcj hun V (mul_mem hc (mul_mem hm (pow_mem ht a))) (pow_mem hg b),
    value_mul_of_mem C hcj hun V hc (mul_mem hm (pow_mem ht a)), value_mul_of_mem C hcj hun V hm (pow_mem ht a),
    value_algebraMap₂, value_pow_of_mem C hcj hun V ht, value_pow_of_mem C hcj hun V hg, value_natCast]

theorem dr_polynomial_expression (C : Cv K Ω) (Δ : CoordinateDerivation₂ C) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (g : C.F) :
    Δ.dr (∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * g ^ n.2) =
      ∑ n ∈ S, algebraMap Ω C.F (c n) * ((n.1 : C.F) * Δ.t₀ ^ (n.1 - 1)) * g ^ n.2 +
      (∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * ((n.2 : C.F) * g ^ (n.2 - 1))) * Δ.dr g := by
  rw [map_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap, Derivation.leibniz_pow,
    Derivation.leibniz_pow, Δ.h₁]
  simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
  ring

end

theorem differenceQuotient_to_vl_dr (hRel : SeparablePolynomialRelation) (hDe2 : Mv.DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P₁ P₂ : C.CurvePlace₂) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω))
    (hG2 : C.IsGenericPointOver (k0 K k Ω) P₂) (hreg1 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₁.1)
    (h12 : PlaceSpecializesTo C (k0 K k Ω) s P₁ P₂) (h22 : PlaceSpecializesTo C (k0 K k Ω) s P₂ P₂)
    (hne : C.vl P₁ Δ.t₀ ≠ C.vl P₂ Δ.t₀) (g : C.F) (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    s.SpecializesTo₂ ((C.vl P₁ g - C.vl P₂ g) / (C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀)) (C.vl P₂ (Δ.dr g)) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hreg2 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₂.1 := fun f hf => mem_place_of_genericPoint C _ P₂ hG2 f hf
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  obtain ⟨S, c, hcK, hFP, hFPy⟩ := hRel p K k Ω hp hU C hC Δ g hg
  have hdg : Δ.dr g ∈ C.FunctionSubfieldOver (k0 K k Ω) := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 g hg
  have hval : ∀ V : C.CurvePlace₂, Δ.t₀ ∈ V.1 → g ∈ V.1 →
      ImplicitDifferentiationAtPlace.P S c (C.vl V Δ.t₀) (C.vl V g) = 0 := by
    intro V ht hgV
    have := congrArg (C.vl V) hFP
    rw [value_sum_of_mem C hcj hun V _ _ (fun n _ => mul_mem (mul_mem (V.2.1 _) (pow_mem ht _)) (pow_mem hgV _))]
      at this
    simp only [value_monomial₂ C hcj hun V ht hgV] at this
    rw [show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂] at this
    exact this
  have mem2 : ∀ n : ℕ × ℕ, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * ((n.2 : C.F) * g ^ (n.2 - 1)) ∈ P₂.1 :=
    fun n => mul_mem (mul_mem (P₂.2.1 _) (pow_mem (hreg2 _ ht₀) _)) (mul_mem (natCast_mem _ _) (pow_mem (hreg2 _ hg) _))
  have mem3 : ∀ n : ℕ × ℕ, algebraMap Ω C.F (c n) * ((n.1 : C.F) * Δ.t₀ ^ (n.1 - 1)) * g ^ n.2 ∈ P₂.1 :=
    fun n => mul_mem (mul_mem (P₂.2.1 _) (mul_mem (natCast_mem _ _) (pow_mem (hreg2 _ ht₀) _))) (pow_mem (hreg2 _ hg) _)
  have hPy : C.vl P₂ (∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * ((n.2 : C.F) * g ^ (n.2 - 1))) =
      ImplicitDifferentiationAtPlace.PartialDerivativeSecondVariable S c (C.vl P₂ Δ.t₀) (C.vl P₂ g) := by
    rw [value_sum_of_mem C hcj hun P₂ _ _ (fun n _ => mem2 n)]
    simp only [value_monomial_natCast_mul_right C hcj hun P₂ (hreg2 _ ht₀) (hreg2 _ hg), ImplicitDifferentiationAtPlace.PartialDerivativeSecondVariable]
  have hPx : C.vl P₂ (∑ n ∈ S, algebraMap Ω C.F (c n) * ((n.1 : C.F) * Δ.t₀ ^ (n.1 - 1)) * g ^ n.2) =
      ImplicitDifferentiationAtPlace.PartialDerivX S c (C.vl P₂ Δ.t₀) (C.vl P₂ g) := by
    rw [value_sum_of_mem C hcj hun P₂ _ _ (fun n _ => mem3 n)]
    simp only [value_monomial_natCast_mul_left C hcj hun P₂ (hreg2 _ ht₀) (hreg2 _ hg), ImplicitDifferentiationAtPlace.PartialDerivX]
  have hFPyF : (∑ n ∈ S, algebraMap Ω C.F (c n) * Δ.t₀ ^ n.1 * ((n.2 : C.F) * g ^ (n.2 - 1))) ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    sum_mem fun n _ => mul_mem (mul_mem (Subfield.subset_closure (Or.inr ⟨c n, hcK n ‹_›, rfl⟩)) (pow_mem ht₀ _))
      (mul_mem (natCast_mem _ _) (pow_mem hg _))
  have hPy0 : ImplicitDifferentiationAtPlace.PartialDerivativeSecondVariable S c (C.vl P₂ Δ.t₀) (C.vl P₂ g) ≠ 0 := by
    rw [← hPy]
    intro h0
    apply hFPy
    refine eq_of_value_eq_at_generic_point C hcj hun _ P₂ hG2 hFPyF (zero_mem _) ?_
    rw [h0, show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]
  have hder := congrArg (C.vl P₂) (dr_polynomial_expression C Δ S c g)
  rw [hFP, map_zero, show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂,
    value_add_of_mem C hcj hun P₂ (sum_mem fun n _ => mem3 n) (mul_mem (sum_mem fun n _ => mem2 n) (hreg2 _ hdg)),
    value_mul_of_mem C hcj hun P₂ (sum_mem fun n _ => mem2 n) (hreg2 _ hdg), hPx, hPy] at hder
  have hvd : C.vl P₂ (Δ.dr g) = -(ImplicitDifferentiationAtPlace.PartialDerivX S c (C.vl P₂ Δ.t₀) (C.vl P₂ g)) /
      ImplicitDifferentiationAtPlace.PartialDerivativeSecondVariable S c (C.vl P₂ Δ.t₀) (C.vl P₂ g) := by
    rw [eq_div_iff hPy0]; linear_combination (-1 : Ω) * hder
  rw [hvd]
  have hcs : ∀ n ∈ S, s.SpecializesTo₂ (c n) (c n) := fun n hn => hs _ (hcK n hn)
  exact ImplicitDifferentiationAtPlace.to_implicit s S c hcs (h12 _ ht₀ (hreg2 _ ht₀)) (h22 _ ht₀ (hreg2 _ ht₀))
    (h12 _ hg (hreg2 _ hg)) (h22 _ hg (hreg2 _ hg))
    (hval P₁ (hreg1 _ ht₀) (hreg1 _ hg)) (hval P₂ (hreg2 _ ht₀) (hreg2 _ hg)) hPy0 hne

end PadicSections.G
