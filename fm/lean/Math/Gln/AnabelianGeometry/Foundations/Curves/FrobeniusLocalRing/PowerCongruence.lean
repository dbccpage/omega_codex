import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusLocalRing.PowerDivisible

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem exists_frobenius_pow_eq_const_add_mul (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (p : ℕ) [ExpChar C.F p]
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) {w τ : C.F} {m c : ℕ} (hwL : w ∈ C.FunctionSubfieldOver L)
    (hτ : B.IsUnif V τ) (hw : V.1.valuation w = V.1.valuation τ ^ m) (hm : m ≤ p ^ c)
    (hwV : w ∈ V.1) (hvw : C.vl V w = 0)
    (hrad : ∀ e ∈ C.FunctionSubfieldOver L, e ∈ V.1 → ∃ n : ℕ, C.vl V e ^ (p ^ n) ∈ L) {x : C.F}
    (hx : x ∈ C.SpanRegularFunctionsOver L V) :
    ∃ N : ℕ, ∃ b' ∈ C.SpanRegularFunctionsOver L V,
      x ^ (p ^ N) = algebraMap Ω C.F (C.vl V x ^ (p ^ N)) + w * b' := by
  have hxV := C.mem_place_of_mem_spanRegularFunctionsOver L V hx
  have hx' := hx
  unfold Cv.SpanRegularFunctionsOver at hx'
  obtain ⟨r, γ, u, hu⟩ := Submodule.mem_span_set'.1 hx'
  have hn : ∀ j, ∃ n : ℕ, C.vl V (u j : C.F) ^ (p ^ n) ∈ L := fun j =>
    hrad _ (u j).2.1 (u j).2.2
  choose n hn using hn
  set N0 := ∑ j, n j with hN0
  have hpow : ∀ j, C.vl V (u j : C.F) ^ (p ^ N0) ∈ L := by
    intro j
    have hle : n j ≤ N0 := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have e : p ^ N0 = p ^ n j * p ^ (N0 - n j) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [e, pow_mul]
    exact pow_mem (hn j) _
  set N := N0 + c with hN
  have hdec : ∀ j, ∃ o ∈ C.SpanRegularFunctionsOver L V, (u j : C.F) ^ (p ^ N) =
      algebraMap Ω C.F (C.vl V (u j : C.F) ^ (p ^ N)) + w * o := by
    intro j
    have huL := (u j).2.1
    have huV := (u j).2.2
    set e := (u j : C.F) ^ (p ^ N0) - algebraMap Ω C.F (C.vl V (u j : C.F) ^ (p ^ N0)) with he
    have heL : e ∈ C.FunctionSubfieldOver L := sub_mem (pow_mem huL _) (C.const_mem_functionSubfieldOver L (hpow j))
    have hpV := C.placeValue_pow₂ hF hΩ V huV (p ^ N0)
    have heV : e ∈ V.1 := sub_mem hpV.1 (C.const_mem_place V _)
    have he0 : C.vl V e = 0 := by
      rw [he, sub_eq_add_neg, C.placeValue_add₂ hF hΩ V hpV.1 (V.1.neg_mem _ (C.const_mem_place V _)),
        C.placeValue_neg₂ hF hΩ V (C.const_mem_place V _), C.placeValue_algebraMap₂ hF hΩ V, hpV.2,
        add_neg_cancel]
    obtain ⟨hoS, hoe⟩ := pow_mul_inv_mem_spanRegularFunctionsOver C hF hΩ p L V hwL hτ hw hm heL heV he0
    refine ⟨e ^ (p ^ c) * w⁻¹, hoS, ?_⟩
    rw [← hoe, he, sub_pow_expChar_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_add, ← hN]
    ring
  choose o ho hoeq using hdec
  set s : Ω := ∑ j, γ j ^ (p ^ N) * C.vl V (u j : C.F) ^ (p ^ N) with hs
  set b' : C.F := ∑ j, γ j ^ (p ^ N) • o j with hb'
  have hb'S : b' ∈ C.SpanRegularFunctionsOver L V :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ho j)
  have hcq : x ^ (p ^ N) = algebraMap Ω C.F s + w * b' := by
    rw [← hu, sum_pow_char_pow]
    simp only [smul_pow, hoeq, hs, hb', map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  have hb'V := C.mem_place_of_mem_spanRegularFunctionsOver L V hb'S
  have hsv : s = C.vl V x ^ (p ^ N) := by
    have h1 := (C.placeValue_pow₂ hF hΩ V hxV (p ^ N)).2
    rw [hcq, C.placeValue_add₂ hF hΩ V (C.const_mem_place V s) (V.1.mul_mem _ _ hwV hb'V),
      C.placeValue_mul₃ hF hΩ V hwV hb'V, hvw, zero_mul, add_zero, C.placeValue_algebraMap₂ hF hΩ V] at h1
    exact h1
  exact ⟨N, b', hb'S, by rw [hcq, hsv]⟩

end PadicSections.G.Mv
