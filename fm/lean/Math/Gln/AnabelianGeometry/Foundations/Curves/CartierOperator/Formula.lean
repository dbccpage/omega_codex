import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical Finset

namespace PadicSections.G.CartierSumValues

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem reg {L : IntermediateField K Ω} {V : C.CurvePlace₂} (hV : C.IsGenericPointOver L V) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) :
    f ∈ V.1 := by
  by_contra hfV
  have hf0 : f ≠ 0 := fun h => hfV (h ▸ V.1.zero_mem)
  have hlt : V.1.valuation f⁻¹ < 1 := by
    have h1 : 1 < V.1.valuation f := by
      rw [← ValuationSubring.valuation_le_one_iff] at hfV; exact lt_of_not_ge hfV
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have hfi : f⁻¹ ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).inv_mem hf
  by_cases hc : f⁻¹ ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, _, hc⟩ := hc
    apply hfV
    have : f = algebraMap Ω C.F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [this]; exact V.2.1 _
  · refine hV f⁻¹ hfi hc ⟨?_, 0, L.zero_mem, by simpa using hlt⟩
    exact (ValuationSubring.valuation_le_one_iff _ _).1 hlt.le

theorem value_ne_zero_of_generic₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {L : IntermediateField K Ω} {V : C.CurvePlace₂}
    (hV : C.IsGenericPointOver L V) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) (hf0 : f ≠ 0) : C.vl V f ≠ 0 := by
  intro h0
  have hfV := reg C hV hf
  have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hfV
  rw [h0, map_zero, sub_zero] at hs
  by_cases hc : f ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, _, rfl⟩ := hc
    rw [C.placeValue_algebraMap₂ hF hΩ V c] at h0
    exact hf0 (by rw [h0, map_zero])
  · exact hV f hf hc ⟨hfV, 0, L.zero_mem, by simpa using hs⟩

theorem value_injective_of_generic (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {L : IntermediateField K Ω}
    {V : C.CurvePlace₂} (hV : C.IsGenericPointOver L V) {f g : C.F} (hf : f ∈ C.FunctionSubfieldOver L) (hg : g ∈ C.FunctionSubfieldOver L)
    (h : C.vl V f = C.vl V g) : f = g := by
  by_contra hne
  have hd : f - g ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).sub_mem hf hg
  apply value_ne_zero_of_generic₂ C hF hΩ hV hd (sub_ne_zero.2 hne)
  have hgV := reg C hV hg
  have e : f - g = f + -g := sub_eq_add_neg f g
  rw [e, C.placeValue_add₂ hF hΩ V (reg C hV hf) (V.1.neg_mem _ hgV), C.placeValue_neg₂ hF hΩ V hgV, h,
    add_neg_cancel]

theorem value_sum_pow_char_mul_pow (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {L : IntermediateField K Ω}
    {V : C.CurvePlace₂} (hV : C.IsGenericPointOver L V) (p : ℕ) (τ : C.F) (hτ : τ ∈ C.FunctionSubfieldOver L) (g : ℕ → C.F)
    (hg : ∀ r, g r ∈ C.FunctionSubfieldOver L) (n : ℕ) :
    (∑ r ∈ range n, g r ^ p * τ ^ r) ∈ C.FunctionSubfieldOver L ∧
      C.vl V (∑ r ∈ range n, g r ^ p * τ ^ r) = ∑ r ∈ range n, C.vl V (g r) ^ p * C.vl V τ ^ r := by
  have hpow : ∀ (y : C.F), y ∈ C.FunctionSubfieldOver L → ∀ m : ℕ, C.vl V (y ^ m) = C.vl V y ^ m := by
    intro y hy m
    induction m with
    | zero => simp [C.placeValue_one_eq_one hF hΩ V]
    | succ m ih =>
      rw [pow_succ, C.placeValue_mul₃ hF hΩ V (reg C hV ((C.FunctionSubfieldOver L).pow_mem hy m)) (reg C hV hy), ih,
        pow_succ]
  induction n with
  | zero => simp [C.placeValue_zero hF hΩ V]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hmem : g n ^ p * τ ^ n ∈ C.FunctionSubfieldOver L :=
      (C.FunctionSubfieldOver L).mul_mem ((C.FunctionSubfieldOver L).pow_mem (hg n) p) ((C.FunctionSubfieldOver L).pow_mem hτ n)
    refine ⟨(C.FunctionSubfieldOver L).add_mem ih.1 hmem, ?_⟩
    rw [C.placeValue_add₂ hF hΩ V (reg C hV ih.1) (reg C hV hmem), ih.2,
      C.placeValue_mul₃ hF hΩ V (reg C hV ((C.FunctionSubfieldOver L).pow_mem (hg n) p)) (reg C hV ((C.FunctionSubfieldOver L).pow_mem hτ n)),
      hpow _ (hg n), hpow _ hτ]

theorem cartier_sum_pow_char_mul_pow {p : ℕ} (hp : p.Prime) [CharP C.F p] (Δ : CoordinateDerivation₂ C)
    (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hsl : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h)
    (hz : ∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f)
    (hfix : ∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f) (g : ℕ → C.F) :
    Δ.CartierOperator p (∑ r ∈ range p, g r ^ p * Δ.t₀ ^ r) = g (p - 1) := by
  have hp0 : 0 < p := hp.pos
  have hca0 : Δ.CartierOperator p 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → C.F), Δ.CartierOperator p (∑ r ∈ S, F r) = ∑ r ∈ S, Δ.CartierOperator p (F r) := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simpa using hca0
    | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hadd, ih]
  have ht0 : Δ.t₀ ≠ 0 := by
    intro h; have := Δ.h₁; rw [h, map_zero] at this; exact zero_ne_one this
  have hlow : ∀ r, r + 1 < p → Δ.CartierOperator p (Δ.t₀ ^ r) = 0 := by
    intro r hr
    rw [hz]
    have hne : ((r + 1 : ℕ) : C.F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff C.F p]
      intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    refine ⟨((r + 1 : ℕ) : C.F)⁻¹ * Δ.t₀ ^ (r + 1), ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow, Δ.h₁]
    have hc : Δ.dr (((r + 1 : ℕ) : C.F)⁻¹) = 0 := by
      have : (((r + 1 : ℕ) : C.F)⁻¹) = algebraMap Ω C.F (((r + 1 : ℕ) : Ω)⁻¹) := by
        rw [map_inv₀, map_natCast]
      rw [this, Derivation.map_algebraMap]
    rw [hc, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_one,
      Nat.add_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have htop : Δ.CartierOperator p (Δ.t₀ ^ (p - 1)) = 1 := by
    have e : Δ.t₀ ^ (p - 1) = Δ.t₀ ^ p * Δ.t₀⁻¹ := by
      have : p = (p - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    have hi : Δ.CartierOperator p Δ.t₀⁻¹ = Δ.t₀⁻¹ := by
      rw [hfix]; refine ⟨Δ.t₀, ht0, ?_⟩
      simp only [CoordinateDerivation₂.dl, Δ.h₁, one_div]
    rw [e, hsl, hi, mul_inv_cancel₀ ht0]
  rw [hsum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [hsl, htop, mul_one]
  · intro r hr hne
    rw [hsl, hlow r (by have := Finset.mem_range.1 hr; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end PadicSections.G.CartierSumValues
