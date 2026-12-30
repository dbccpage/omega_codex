import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.PolynomialDerivation
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.VanishingStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationPreservesValuationRing_of (hKa0 : KodairaSpencerStatement) (hDe : DerivationStatement) : DerivationPreservesValuationRing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C' hC' P hP L₁ b hL₁ hbk hbp hbL D hDer hD0 hD1 s u' rd' rp'
    hs hR' a ha haw
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : CharP C'.F p := charP_of_injective_algebraMap (algebraMap K C'.F).injective p
  obtain ⟨Δ'⟩ := hDe p K k Ω hp hU C' hC'
  obtain ⟨-, hLf₀, -, hreg₀⟩ := adjoinRootDerivation_mem_valuationRing hKa0 hp hU C' hC' Δ' L₁ b hbp hbL
  obtain ⟨hb'E, hFn2⟩ := functionsOverAdjoinRoot_holds p K k Ω hp hU C' hC' L₁ b hbp hbL
  have hb'p : (algebraMap Ω C'.F b) ^ p ∈ C'.FunctionSubfieldOver L₁ := by
    rw [← map_pow]; exact Subfield.subset_closure (Or.inr ⟨_, hbp, rfl⟩)
  have hregP : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have hL₂ : L₁ ⊔ IntermediateField.adjoin K {b} ≤ k0 K k Ω :=
    sup_le hL₁ ((IntermediateField.adjoin_simple_le_iff).2 hbk)
  have hGp2 : C'.IsGenericPointOver (L₁ ⊔ IntermediateField.adjoin K {b}) P :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' _).2 P).1.2 (fun f hf => hregP f (FL_mono₂ C' hL₂ hf))
  have hE2L2 : C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} ≤
      C'.ptF (L₁ ⊔ IntermediateField.adjoin K {b}) P := by
    refine sup_le (ptF_mono C' P le_sup_left) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin K _ (Or.inl ((le_sup_right :
      IntermediateField.adjoin K {b} ≤ _) (IntermediateField.mem_adjoin_simple_self K b)))
  obtain ⟨⟨g, ⟨hgF, hg⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C' hC' _).2 P).2.1 hGp2 a (hE2L2 ha)
  have hgk : g ∈ C'.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C' hL₂ hgF
  have hR6 := hR'.2.2.2.2.2.1
  have hR4 := hR'.2.2.2.1
  have hR8 := hR'.2.2.2.2.2.2.2.1
  have hgU : g ∈ (rp' P).1 := by
    by_contra hgn
    have hg0 : g ≠ 0 := fun h0 => hgn (h0 ▸ (rp' P).1.zero_mem)
    have hvg : 1 < (rp' P).1.valuation g := by
      rw [← not_le, (rp' P).1.valuation_le_one_iff]; exact hgn
    have hvi : (rp' P).1.valuation g⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvg
    have hgi : g⁻¹ ∈ (rp' P).1 := ((rp' P).1.valuation_le_one_iff _).1 hvi.le
    have hgik : g⁻¹ ∈ C'.FunctionSubfieldOver (k0 K k Ω) := inv_mem hgk
    obtain ⟨hu, hrd⟩ := hR4 _ hgik
    obtain ⟨-, hTo⟩ := hR8 ⟨g⁻¹, hu⟩ (rp' P) (fun x hx => (hR6 x _ hgik (hx ▸ hgi)).1)
    have h1 := hTo P rfl
    simp only [hrd] at h1
    have hv0 : C'.vl (rp' P) g⁻¹ = 0 := by
      apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃
      rw [map_zero, sub_zero]; exact hvi
    rw [hv0] at h1
    obtain ⟨hw, hρ⟩ := h1
    have hgP : g ∈ P.1 := hregP g hgk
    have hgiP : g⁻¹ ∈ P.1 := hregP _ hgik
    have hprod : C'.vl P g * C'.vl P g⁻¹ = 1 := by
      rw [← PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ hgP hgiP, mul_inv_cancel₀ hg0, ← map_one (algebraMap Ω C'.F),
        PlaceValueLinearity.value_algebraMap₃]
    rw [hg] at hprod
    have e : (⟨a, haw⟩ : s.w) * ⟨C'.vl P g⁻¹, hw⟩ = 1 := Subtype.ext hprod
    have := congrArg s.ρ e
    rw [map_mul, hρ, mul_zero, map_one] at this
    exact zero_ne_one this
  set δ' := AdjoinRootDerivation (C'.FunctionSubfieldOver L₁) (algebraMap Ω C'.F b)
  have hδgU : δ' g ∈ (rp' P).1 := hreg₀ (rp' P) g hgF hgU
  have hδgF : δ' g ∈ C'.FunctionSubfieldOver (L₁ ⊔ IntermediateField.adjoin K {b}) := (hLf₀.1 g hgF g hgF).1
  have hδgw : C'.vl P (δ' g) ∈ s.w := (hR6 P _ (FL_mono₂ C' hL₂ hδgF) hδgU).2
  obtain ⟨q, rfl⟩ := hFn2 g hgF
  let ψ : C'.FunctionSubfieldOver L₁ →+* (C'.ptF L₁ P).toSubfield :=
    { toFun := fun f => ⟨C'.vl P f, IntermediateField.subset_adjoin K _
        (Or.inr ⟨f, f.2, hregP _ (FL_mono₂ C' hL₁ f.2), rfl⟩)⟩
      map_one' := by
        apply Subtype.ext
        show C'.vl P 1 = 1
        rw [← map_one (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃]
      map_mul' := fun f f' => by
        apply Subtype.ext
        exact PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ (hregP _ (FL_mono₂ C' hL₁ f.2))
          (hregP _ (FL_mono₂ C' hL₁ f'.2))
      map_zero' := by
        apply Subtype.ext
        show C'.vl P 0 = 0
        rw [← map_zero (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃]
      map_add' := fun f f' => by
        apply Subtype.ext
        exact PlaceValueLinearity.value_add₂ C' hC'.1 P _ _ (hregP _ (FL_mono₂ C' hL₁ f.2))
          (hregP _ (FL_mono₂ C' hL₁ f'.2)) }
  have hcomp : ∀ r : (C'.FunctionSubfieldOver L₁)[X], C'.vl P (aeval (algebraMap Ω C'.F b) r) = aeval b (r.map ψ) := by
    intro r
    rw [aeval_eq_sum_range' (n := r.natDegree + 1) (Nat.lt_succ_self _),
      aeval_eq_sum_range' (n := r.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    have hmem : ∀ i ∈ Finset.range (r.natDegree + 1),
        r.coeff i • (algebraMap Ω C'.F b) ^ i ∈ P.1 := by
      intro i _
      rw [Algebra.smul_def, ← map_pow]
      exact P.1.mul_mem _ _ (hregP _ (FL_mono₂ C' hL₁ (r.coeff i).2)) (P.2.1 _)
    rw [PlaceValueLinearity.value_sum₂ C' hC'.1 P _ _ hmem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, Algebra.smul_def, Algebra.smul_def, ← map_pow,
      PlaceValueLinearity.value_mul₃ C' hC'.1 P (algebraMap (C'.FunctionSubfieldOver L₁) C'.F (r.coeff i)) (algebraMap Ω C'.F (b ^ i))
        (hregP _ (FL_mono₂ C' hL₁ (r.coeff i).2)) (P.2.1 _), PlaceValueLinearity.value_algebraMap₃]
    rfl
  have hL₁E : (C'.ptF L₁ P).toSubfield ≤ (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield :=
    fun x hx => (le_sup_left : C'.ptF L₁ P ≤ _) hx
  have hbS : b ∈ (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield :=
    (le_sup_right : IntermediateField.adjoin K {b} ≤ _) (IntermediateField.mem_adjoin_simple_self K b)
  have hDa : D a = C'.vl P (δ' (aeval (algebraMap Ω C'.F b) q)) := by
    rw [← hg, hcomp, derivation_aeval_eq_aeval_derivative _ _ b D hDer hL₁E hbS hD0 hD1,
      show δ' (aeval (algebraMap Ω C'.F b) q) = AdjoinRootDerivation (C'.FunctionSubfieldOver L₁) (algebraMap Ω C'.F b)
        (aeval (algebraMap Ω C'.F b) q) from rfl,
      adjoinRootDerivation_aeval (C'.FunctionSubfieldOver L₁) (algebraMap Ω C'.F b) p hp hb'p hb'E, hcomp, derivative_map]
  rw [hDa]; exact hδgw

end PadicSections.G.Mv
