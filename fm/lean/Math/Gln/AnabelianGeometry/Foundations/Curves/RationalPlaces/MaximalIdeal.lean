import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.ConstantProjection
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem mem_and_placeValue_eq_zero_of_isUnif (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {h : C.F}
    (hunif : B.IsUnif V h) : h ∈ V.1 ∧ C.vl V h = 0 := by
  have h1 : V.1.valuation (h - algebraMap Ω C.F 0) < 1 := by rw [map_zero, sub_zero]; exact hunif.1
  exact ⟨(V.1.valuation_le_one_iff h).1 hunif.1.le, C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V h1⟩

theorem mul_inv_mem_spanRegularFunctionsOver (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) {h : C.F} (hhL : h ∈ C.FunctionSubfieldOver L) (hunif : B.IsUnif V h) {e : C.F} (heL : e ∈ C.FunctionSubfieldOver L)
    (heV : e ∈ V.1) (he0 : C.vl V e = 0) :
    e * h⁻¹ ∈ C.SpanRegularFunctionsOver L V ∧ e = h * (e * h⁻¹) := by
  have hh0 : h ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne V hunif
  have hlt : V.1.valuation e < 1 := by
    have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V heV
    rwa [he0, map_zero, sub_zero] at this
  have hle : V.1.valuation e ≤ V.1.valuation h := hunif.2 e hlt
  have hvh : V.1.valuation h ≠ 0 := by simpa using hh0
  have hmem : e * h⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_inv₀]
    calc V.1.valuation e * (V.1.valuation h)⁻¹ ≤ V.1.valuation h * (V.1.valuation h)⁻¹ :=
          mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hvh
  refine ⟨C.mem_spanRegularFunctionsOver L V (mul_mem heL (inv_mem hhL)) hmem, ?_⟩
  field_simp

theorem exists_frobenius_pow_eq_placeValue_pow_add_mul (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (p : ℕ) [ExpChar C.F p]
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) {h : C.F} (hhL : h ∈ C.FunctionSubfieldOver L) (hunif : B.IsUnif V h)
    (hrad : ∀ e ∈ C.FunctionSubfieldOver L, e ∈ V.1 → ∃ n : ℕ, C.vl V e ^ (p ^ n) ∈ L) {c : C.F}
    (hc : c ∈ C.SpanRegularFunctionsOver L V) :
    ∃ N : ℕ, ∃ b' ∈ C.SpanRegularFunctionsOver L V,
      c ^ (p ^ N) = algebraMap Ω C.F (C.vl V c ^ (p ^ N)) + h * b' := by
  have hcV := C.mem_place_of_mem_spanRegularFunctionsOver L V hc
  have hc' := hc
  unfold SpanRegularFunctionsOver at hc'
  obtain ⟨m, γ, u, hu⟩ := Submodule.mem_span_set'.1 hc'
  have hn : ∀ j, ∃ n : ℕ, C.vl V (u j : C.F) ^ (p ^ n) ∈ L := fun j =>
    hrad _ (u j).2.1 (u j).2.2
  choose n hn using hn
  set N := ∑ j, n j with hN
  have hpow : ∀ j, C.vl V (u j : C.F) ^ (p ^ N) ∈ L := by
    intro j
    have hle : n j ≤ N := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have e : p ^ N = p ^ n j * p ^ (N - n j) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [e, pow_mul]
    exact pow_mem (hn j) _
  have hdec : ∀ j, ∃ o ∈ C.SpanRegularFunctionsOver L V, (u j : C.F) ^ (p ^ N) =
      algebraMap Ω C.F (C.vl V (u j : C.F) ^ (p ^ N)) + h * o := by
    intro j
    have huL := (u j).2.1
    have huV := (u j).2.2
    set e := (u j : C.F) ^ (p ^ N) - algebraMap Ω C.F (C.vl V (u j : C.F) ^ (p ^ N)) with he
    have heL : e ∈ C.FunctionSubfieldOver L := sub_mem (pow_mem huL _) (C.const_mem_functionSubfieldOver L (hpow j))
    have hpV := C.placeValue_pow₂ hF hΩ V huV (p ^ N)
    have heV : e ∈ V.1 := sub_mem hpV.1 (C.const_mem_place V _)
    have he0 : C.vl V e = 0 := by
      rw [he, sub_eq_add_neg, C.placeValue_add₂ hF hΩ V hpV.1 (V.1.neg_mem _ (C.const_mem_place V _)),
        C.placeValue_neg₂ hF hΩ V (C.const_mem_place V _), C.placeValue_algebraMap₂ hF hΩ V, hpV.2,
        add_neg_cancel]
    obtain ⟨hoS, hoe⟩ := C.mul_inv_mem_spanRegularFunctionsOver hF hΩ L V hhL hunif heL heV he0
    refine ⟨e * h⁻¹, hoS, ?_⟩
    rw [← hoe, he]
    ring
  choose o ho hoeq using hdec
  set s : Ω := ∑ j, γ j ^ (p ^ N) * C.vl V (u j : C.F) ^ (p ^ N) with hs
  set b' : C.F := ∑ j, γ j ^ (p ^ N) • o j with hb'
  have hb'S : b' ∈ C.SpanRegularFunctionsOver L V :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ho j)
  have hcq : c ^ (p ^ N) = algebraMap Ω C.F s + h * b' := by
    rw [← hu, sum_pow_char_pow]
    simp only [smul_pow, hoeq, hs, hb', map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  have hvh := C.mem_and_placeValue_eq_zero_of_isUnif hF hΩ V hunif
  have hb'V := C.mem_place_of_mem_spanRegularFunctionsOver L V hb'S
  have hsv : s = C.vl V c ^ (p ^ N) := by
    have h1 := (C.placeValue_pow₂ hF hΩ V hcV (p ^ N)).2
    rw [hcq, C.placeValue_add₂ hF hΩ V (C.const_mem_place V s) (V.1.mul_mem _ _ hvh.1 hb'V),
      C.placeValue_mul₃ hF hΩ V hvh.1 hb'V, hvh.2, zero_mul, add_zero, C.placeValue_algebraMap₂ hF hΩ V] at h1
    exact h1
  exact ⟨N, b', hb'S, by rw [hcq, hsv]⟩

end Cv

end PadicSections.G.ThetaVarieties
