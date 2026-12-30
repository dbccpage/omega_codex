import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusLocalRing.PowerCongruence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pow_mul_inv_mem_valuationSubring {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    {w τ e : C.F} {m q : ℕ} (hτ : B.IsUnif V τ) (hw : V.1.valuation w = V.1.valuation τ ^ m)
    (hm : m ≤ q) (hlt : V.1.valuation e < 1) : e ^ q * w⁻¹ ∈ V.1 := by
  have hτ0 : τ ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne V hτ
  have hvτ : V.1.valuation τ ≠ 0 := by simpa using hτ0
  have hvw : V.1.valuation w ≠ 0 := by rw [hw]; exact pow_ne_zero _ hvτ
  have hle : V.1.valuation e ≤ V.1.valuation τ := hτ.2 e hlt
  have hτ1 : V.1.valuation τ ≤ 1 := hτ.1.le
  have hle2 : V.1.valuation (e ^ q) ≤ V.1.valuation w := by
    rw [map_pow, hw]
    calc V.1.valuation e ^ q ≤ V.1.valuation τ ^ q := pow_le_pow_left₀ zero_le hle _
      _ ≤ V.1.valuation τ ^ m := pow_le_pow_right_of_le_one' hτ1 hm
  rw [← V.1.valuation_le_one_iff, map_mul, map_inv₀]
  calc V.1.valuation (e ^ q) * (V.1.valuation w)⁻¹ ≤
        V.1.valuation w * (V.1.valuation w)⁻¹ := mul_le_mul_left hle2 _
    _ = 1 := mul_inv_cancel₀ hvw

theorem rd0_of (hGn : PlaceDivisorTowerClause) : LocalEquationAuxiliaryD := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd L V τ w m c hsep hwL hτ hw hm1 hmc f hfL hfV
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
  have hτ0 : τ ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne V hτ
  have hvτ : V.1.valuation τ ≠ 0 := by simpa using hτ0
  have hvw0 : V.1.valuation w ≠ 0 := by rw [hw]; exact pow_ne_zero _ hvτ
  have hwlt : V.1.valuation w < 1 := by
    rw [hw]; exact pow_lt_one₀ zero_le hτ.1 (by omega)
  have hwV : w ∈ V.1 := (V.1.valuation_le_one_iff w).1 hwlt.le
  have hwlt' : V.1.valuation (w - algebraMap Ω C.F 0) < 1 := by rw [map_zero, sub_zero]; exact hwlt
  have hvw : C.vl V w = 0 := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V hwlt'
  have hnG : ¬ C.IsGenericPointOver L V := by
    intro hG
    refine hG w hwL ?_ ⟨hwV, 0, IntermediateField.zero_mem _, hwlt'⟩
    rintro ⟨a, -, ha⟩
    have h0 : a = 0 := by rw [← C.placeValue_algebraMap₂ hF hΩ V a, ha, hvw]
    rw [h0, map_zero] at ha
    exact hvw0 (by rw [← ha, map_zero])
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
  set a := C.vl V f with ha
  set q := p ^ c with hq
  have hflt : V.1.valuation (f - algebraMap Ω C.F a) < 1 := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hfV
  set G := (f - algebraMap Ω C.F a) ^ q * w⁻¹ with hG
  have hGV : G ∈ V.1 := pow_mul_inv_mem_valuationSubring C V hτ hw hmc hflt
  obtain ⟨b, c', hb, hc, hvc, hGc⟩ := (hGn p K k Ω hp hU C hmd).2.2.2 V G hGV
  have hmono : Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ≤ C.SpanRegularFunctionsOver L V :=
    Submodule.span_mono fun x hx => ⟨Subfield.subset_closure (Or.inl hx.1), hx.2⟩
  have hbS := hmono hb
  have hcS := hmono hc
  obtain ⟨N, b', hb'S, hcq⟩ := exists_frobenius_pow_eq_const_add_mul C hF hΩ p L V hwL hτ hw hmc hwV hvw hrad hcS
  rw [hvc, one_pow, map_one] at hcq
  have hP : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.pos
  have e3 : c' ^ (p ^ N) = c' ^ (p ^ N - 1) * c' := by rw [← pow_succ, Nat.sub_add_cancel hP]
  set g := f ^ q with hgdef
  set E := g - algebraMap Ω C.F (a ^ q) with hE
  have hEq : E = (f - algebraMap Ω C.F a) ^ q := by
    rw [hE, hgdef, hq, sub_pow_expChar_pow, map_pow]
  have hw0 : w ≠ 0 := by rintro rfl; exact hvw0 (by simp)
  have e1 : E * c' = w * b := by
    rw [← hGc, hG, hEq]
    field_simp
  have hrel : E = w * (b * c' ^ (p ^ N - 1) - E * b') := by
    linear_combination (-E) * hcq + c' ^ (p ^ N - 1) * e1 + E * e3
  have hgL : g ∈ C.FunctionSubfieldOver L := pow_mem hfL _
  have hgV := C.placeValue_pow₂ hF hΩ V hfV q
  have hES : E ∈ C.SpanRegularFunctionsOver L V :=
    sub_mem (C.mem_spanRegularFunctionsOver L V hgL hgV.1) (C.algebraMap_mem_spanRegularFunctionsOver L V _)
  have hBS : b * c' ^ (p ^ N - 1) - E * b' ∈ C.SpanRegularFunctionsOver L V :=
    sub_mem (C.mul_mem_spanRegularFunctionsOver L V hbS (C.pow_mem_spanRegularFunctionsOver L V hcS _))
      (C.mul_mem_spanRegularFunctionsOver L V hES hb'S)
  obtain ⟨π, hπ⟩ := Cv.exists_dual_apply_one_eq_one (K := K) L
  obtain ⟨B', hB'S, hB'⟩ := C.exists_sub_projection_eq_mul L V hLD π hπ hgL hwL hBS hrel
  have hB'V := C.mem_place_of_mem_spanRegularFunctionsOver L V hB'S
  have hg' : g = algebraMap Ω C.F ((π (a ^ q) : L) : Ω) + w * B' := by
    rw [← hB']
    ring
  have hval : a ^ q = ((π (a ^ q) : L) : Ω) := by
    have h1 := hgV.2
    rw [← hgdef, hg', C.placeValue_add₂ hF hΩ V (C.const_mem_place V _) (V.1.mul_mem _ _ hwV hB'V),
      C.placeValue_mul₃ hF hΩ V hwV hB'V, hvw, zero_mul, add_zero, C.placeValue_algebraMap₂ hF hΩ V] at h1
    exact h1.symm
  rw [hval]
  exact (π (a ^ q)).2

end PadicSections.G.Mv
