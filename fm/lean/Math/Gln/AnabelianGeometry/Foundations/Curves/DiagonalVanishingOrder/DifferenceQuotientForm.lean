import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.DividedDifferences
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

open Classical MvPolynomial

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem value_mvPolynomial_aeval {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hcj : C.HasLaurentCoefficients)
    (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂) {t g : C.F} (ht : t ∈ V.1) (hg : g ∈ V.1)
    (P : MvPolynomial (Fin 2) K) :
    aeval ![t, g] P ∈ V.1 ∧ C.vl V (aeval ![t, g] P) = aeval ![C.vl V t, C.vl V g] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply K Ω C.F]
    exact ⟨V.2.1 _, value_algebraMap₂ C V _⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨V.1.add_mem _ _ hP.1 hQ.1, by rw [value_add_of_mem C hcj hun V hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P n hP =>
    obtain rfl | rfl : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    · simp only [map_mul, aeval_X, Matrix.cons_val_zero]
      exact ⟨V.1.mul_mem _ _ hP.1 ht, by rw [value_mul_of_mem C hcj hun V hP.1 ht, hP.2]⟩
    · simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨V.1.mul_mem _ _ hP.1 hg, by rw [value_mul_of_mem C hcj hun V hP.1 hg, hP.2]⟩

theorem differenceQuotient_of_mem_baseFunctionField {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P₁ P₂ : C.CurvePlace₂) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω))
    (hG2 : C.IsGenericPointOver (k0 K k Ω) P₂) (hreg1 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₁.1)
    (h12 : PlaceSpecializesTo C (k0 K k Ω) s P₁ P₂) (h22 : PlaceSpecializesTo C (k0 K k Ω) s P₂ P₂)
    (hne : C.vl P₁ Δ.t₀ ≠ C.vl P₂ Δ.t₀) (g : C.F) (hg : g ∈ C.F₀) :
    s.SpecializesTo₂ ((C.vl P₁ g - C.vl P₂ g) / (C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀)) (C.vl P₂ (Δ.dr g)) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hreg2 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₂.1 := fun f hf => mem_place_of_genericPoint C _ P₂ hG2 f hf
  have hF0 : ∀ x ∈ C.F₀, x ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun x hx => Subfield.subset_closure (Or.inl hx)
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := hF0 _ Δ.h₀
  have hgF : g ∈ C.FunctionSubfieldOver (k0 K k Ω) := hF0 _ hg
  obtain ⟨P, hPv, hP1⟩ := exists_relation_pderiv_ne_zero hp hU C hC Δ g hg
  have hvS : ∀ j, ![Δ.t₀, g] j ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun j => by fin_cases j <;> simp [ht₀, hgF]
  have hzD : DerOn (C.FunctionSubfieldOver (k0 K k Ω)) (fun _ => (0 : C.F)) := fun a _ b _ =>
    ⟨(C.FunctionSubfieldOver _).zero_mem, by simp, by simp⟩
  have hzK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ (fun _ => (0 : C.F)) (algebraMap K C.F c) = 0 :=
    fun c => ⟨hF0 _ (hC.2.2.2.1 c), rfl⟩
  have hmem : ∀ Q : MvPolynomial (Fin 2) K, aeval ![Δ.t₀, g] Q ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun Q =>
    (derOn_aeval_chain_rule (C.FunctionSubfieldOver _) _ hzD hzK _ hvS Q).1
  have hvT : ∀ j, ![Δ.t₀, g] j ∈ (⊤ : Subfield C.F) := fun j => Subfield.mem_top _
  have hdrD : DerOn (⊤ : Subfield C.F) Δ.dr := fun a _ b _ =>
    ⟨Subfield.mem_top _, map_add Δ.dr a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hdrK : ∀ c : K, algebraMap K C.F c ∈ (⊤ : Subfield C.F) ∧ Δ.dr (algebraMap K C.F c) = 0 :=
    fun c => ⟨Subfield.mem_top _, by rw [IsScalarTower.algebraMap_apply K Ω C.F, Derivation.map_algebraMap]⟩
  have h2 := (derOn_aeval_chain_rule ⊤ Δ.dr hdrD hdrK ![Δ.t₀, g] hvT P).2
  rw [hPv, map_zero, Fin.sum_univ_two] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Δ.h₁, mul_one] at h2
  have hdg : Δ.dr g ∈ C.FunctionSubfieldOver (k0 K k Ω) := ((derivationStatementTwo_holds p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 g hgF
  have v0 := value_mvPolynomial_aeval C hcj hun P₂ (hreg2 _ ht₀) (hreg2 _ hgF) (pderiv 0 P)
  have v1 := value_mvPolynomial_aeval C hcj hun P₂ (hreg2 _ ht₀) (hreg2 _ hgF) (pderiv 1 P)
  have hval2 := congrArg (C.vl P₂) h2
  rw [value_add_of_mem C hcj hun P₂ v0.1 (P₂.1.mul_mem _ _ v1.1 (hreg2 _ hdg)),
    value_mul_of_mem C hcj hun P₂ v1.1 (hreg2 _ hdg), v0.2, v1.2,
    show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂] at hval2
  have hd1 : aeval ![C.vl P₂ Δ.t₀, C.vl P₂ g] (pderiv 1 P) ≠ 0 := by
    rw [← v1.2]
    intro h0
    apply hP1
    refine eq_of_value_eq_at_generic_point C hcj hun _ P₂ hG2 (hmem _) (zero_mem _) ?_
    rw [h0, show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]
  have hvd : C.vl P₂ (Δ.dr g) = -(aeval ![C.vl P₂ Δ.t₀, C.vl P₂ g] (pderiv 0 P)) /
      aeval ![C.vl P₂ Δ.t₀, C.vl P₂ g] (pderiv 1 P) := by
    rw [eq_div_iff hd1]; linear_combination (-1 : Ω) * hval2
  have hz : ∀ V : C.CurvePlace₂, Δ.t₀ ∈ V.1 → g ∈ V.1 → aeval ![C.vl V Δ.t₀, C.vl V g] P = 0 := by
    intro V ht hgV
    rw [← (value_mvPolynomial_aeval C hcj hun V ht hgV P).2, hPv,
      show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]
  have hK : ∀ c : K, s.SpecializesTo₂ (algebraMap K Ω c) (algebraMap K Ω c) := fun c =>
    hs _ ⟨algebraMap K k c, (IsScalarTower.algebraMap_apply K k Ω c).symm⟩
  obtain ⟨A, B', e, -, tB, -, -⟩ := dividedDifference_aeval_specializes s hK P (h12 _ ht₀ (hreg2 _ ht₀)) (h22 _ ht₀ (hreg2 _ ht₀))
    (h12 _ hgF (hreg2 _ hgF)) (h22 _ hgF (hreg2 _ hgF))
  obtain ⟨A', B'', e', tA, tB', -, -⟩ := dividedDifference_aeval_specializes s hK P (h12 _ ht₀ (hreg2 _ ht₀)) (h22 _ ht₀ (hreg2 _ ht₀))
    (h12 _ hgF (hreg2 _ hgF)) (h22 _ hgF (hreg2 _ hgF))
  rw [hz P₁ (hreg1 _ ht₀) (hreg1 _ hgF), hz P₂ (hreg2 _ ht₀) (hreg2 _ hgF), sub_zero] at e'
  have hB0 : B'' ≠ 0 := by
    rintro hB0; rw [hB0] at tB'
    exact hd1 (to_unique s tB' (ImplicitDifferentiationAtPlace.to_zero s))
  have hsub : C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀ ≠ 0 := sub_ne_zero.2 hne
  have eq : (C.vl P₁ g - C.vl P₂ g) / (C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀) = -A' / B'' := by
    rw [div_eq_div_iff hsub hB0]; linear_combination (-1 : Ω) * e'
  rw [eq, hvd]
  exact to_div s (ImplicitDifferentiationAtPlace.to_neg s tA) tB' hd1

end PadicSections.G
