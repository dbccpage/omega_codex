import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.MaximalIdeal
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.Pencil

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem rationalPointOfUniformizer_of (hGn : PlaceDivisorTowerClause) : RationalPointOfUniformizer := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd L h V hsep hhL hunif
  have hF := hmd.1
  have hΩ := hU.2.2.1
  have hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0 :=
    fun π n a x hx h0 => placeDivisorFirstStatement_holds p K k Ω hp hU C hmd L π n a x hx h0
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have : ExpChar C.F p := ExpChar.prime hp
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : ExpChar L p := ExpChar.prime hp
  have := hsep
  obtain ⟨hhV, hvh⟩ := C.mem_and_placeValue_eq_zero_of_isUnif hF hΩ V hunif
  have hhc : h ∉ Set.range (algebraMap Ω C.F) := PadicSections.G.UniformizerValuationBounds.uniformizer_notMem_range_algebraMap V hunif
  have hnG : ¬ C.IsGenericPointOver L V := fun hG => hG h hhL (by rintro ⟨c, -, hc⟩; exact hhc ⟨c, hc⟩)
    ⟨hhV, 0, IntermediateField.zero_mem _, by rw [map_zero, sub_zero]; exact hunif.1⟩
  have hGv := genericValuesStatement_holds p K k Ω hp hU C hmd L
  have hrad : ∀ e ∈ C.FunctionSubfieldOver L, e ∈ V.1 → ∃ n : ℕ, C.vl V e ^ (p ^ n) ∈ L := by
    intro e heL heV
    have halg : IsAlgebraic L (C.vl V e) := (hGv.2 V).2.2.1 hnG _
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨e, heL, heV, rfl⟩))
    let x : algebraicClosure L Ω := ⟨C.vl V e, mem_algebraicClosure_iff.2 halg⟩
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem L p x
    refine ⟨n, ?_⟩
    have hxy : ((algebraMap L (algebraicClosure L Ω) y : algebraicClosure L Ω) : Ω) =
        C.vl V e ^ (p ^ n) := by
      rw [hy]
      rfl
    rw [← hxy]
    exact y.2
  refine ⟨⟨h, hhL, hunif⟩, fun f hf hfV => ⟨C.vl V f, ?_, C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hfV⟩⟩
  set a := C.vl V f with ha
  have hh0 : h ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne V hunif
  have hlt : V.1.valuation (f - algebraMap Ω C.F a) < 1 := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hfV
  have hle : V.1.valuation (f - algebraMap Ω C.F a) ≤ V.1.valuation h := hunif.2 _ hlt
  have hvh0 : V.1.valuation h ≠ 0 := by simpa using hh0
  set g := (f - algebraMap Ω C.F a) * h⁻¹ with hg
  have hgV : g ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, hg, map_mul, map_inv₀]
    calc V.1.valuation (f - algebraMap Ω C.F a) * (V.1.valuation h)⁻¹ ≤
          V.1.valuation h * (V.1.valuation h)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hvh0
  obtain ⟨b, c, hb, hc, hvc, hgc⟩ := (hGn p K k Ω hp hU C hmd).2.2.2 V g hgV
  have hmono : Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ≤ C.SpanRegularFunctionsOver L V :=
    Submodule.span_mono fun x hx => ⟨Subfield.subset_closure (Or.inl hx.1), hx.2⟩
  have hbS := hmono hb
  have hcS := hmono hc
  obtain ⟨N, b', hb'S, hcq⟩ := C.exists_frobenius_pow_eq_placeValue_pow_add_mul hF hΩ p L V hhL hunif hrad hcS
  rw [hvc, one_pow, map_one] at hcq
  have hq : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.pos
  have e3 : c ^ (p ^ N) = c ^ (p ^ N - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have e1 : (f - algebraMap Ω C.F a) * c = h * b := by
    rw [← hgc, hg]
    field_simp
  have hrel : f - algebraMap Ω C.F a =
      h * (b * c ^ (p ^ N - 1) - (f - algebraMap Ω C.F a) * b') := by
    linear_combination (-(f - algebraMap Ω C.F a)) * hcq + c ^ (p ^ N - 1) * e1 +
      (f - algebraMap Ω C.F a) * e3
  have hBS : b * c ^ (p ^ N - 1) - (f - algebraMap Ω C.F a) * b' ∈ C.SpanRegularFunctionsOver L V :=
    sub_mem (C.mul_mem_spanRegularFunctionsOver L V hbS (C.pow_mem_spanRegularFunctionsOver L V hcS _))
      (C.mul_mem_spanRegularFunctionsOver L V (sub_mem (C.mem_spanRegularFunctionsOver L V hf hfV) (C.algebraMap_mem_spanRegularFunctionsOver L V a))
        hb'S)
  obtain ⟨π, hπ⟩ := Cv.exists_dual_apply_one_eq_one (K := K) L
  obtain ⟨B', hB'S, hB'⟩ := C.exists_sub_projection_eq_mul L V hLD π hπ hf hhL hBS hrel
  have hB'V := C.mem_place_of_mem_spanRegularFunctionsOver L V hB'S
  have hf' : f = algebraMap Ω C.F ((π a : L) : Ω) + h * B' := by
    rw [← hB']
    ring
  have hval : a = ((π a : L) : Ω) := by
    rw [ha]
    conv_lhs => rw [hf']
    rw [C.placeValue_add₂ hF hΩ V (C.const_mem_place V _) (V.1.mul_mem _ _ hhV hB'V),
      C.placeValue_mul₃ hF hΩ V hhV hB'V, hvh, zero_mul, add_zero, C.placeValue_algebraMap₂ hF hΩ V]
  rw [hval]
  exact (π a).2

end PadicSections.G.ThetaVarieties
