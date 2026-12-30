import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.ShiftedParameter

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem le_of_mul_le_mul_left_of_ne_zero {G : Type} [LinearOrderedCommGroupWithZero G] {a b c : G} (ha : a ≠ 0)
    (h : a * b ≤ a * c) : b ≤ c := by
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.2 (mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 ha)))

theorem laurentCoeff_uniformizer_pow_mul₂ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) :
    ∀ (m : ℕ) (j : ℤ) (f : C.F), C.cf V t (j - m) (t ^ m * f) = C.cf V t j f := by
  intro m
  induction m with
  | zero => intro j f; simp
  | succ m ih =>
    intro j f
    rw [pow_succ', mul_assoc, laurentCoeff_uniformizer_mul hc ht, show j - ((m + 1 : ℕ) : ℤ) + 1 = j - m by
      push_cast; ring, ih]

theorem laurentCoeff_specializes_to_reduction_coeff (hc : C.HasLaurentCoefficients)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) (x : C.CurvePlace₂) {τ τ' : C.F} (hτ : τ ∈ u)
    (hrdτ : rd ⟨τ, hτ⟩ = τ') (hux : B.IsUnif x τ) (huy : B.IsUnif (rp x) τ')
    (hval : ∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → x'.1.valuation τ = 1) :
    ∀ (n : ℕ) (f : u), (∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (f : C.F) ∈ x'.1) → (f : C.F) ∈ x.1 →
      s.SpecializesTo₂ (C.cf x τ (-(n : ℤ)) f) (C.cf (rp x) τ' (-(n : ℤ)) (rd f)) := by
  obtain ⟨-, hloc, h3, -, -, -, -, h8, -⟩ := hR
  have hall : ∀ f : u, (∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (f : C.F) ∈ x'.1) → (f : C.F) ∈ x.1 →
      ∀ x', rp x' = rp x → (f : C.F) ∈ x'.1 := by
    intro f hH hx x' hx'
    by_cases he : x' = x
    · rw [he]; exact hx
    · exact hH x' hx' he
  intro n
  induction n with
  | zero =>
    intro f hH hx
    obtain ⟨hry, hT⟩ := h8 f (rp x) (hall f hH hx)
    simp only [Nat.cast_zero, neg_zero]
    rw [← (hc x τ hux).2.2.2 _ hx, ← (hc (rp x) τ' huy).2.2.2 _ hry]
    exact hT x rfl
  | succ n ih =>
    intro f hH hx
    obtain ⟨hry, hT⟩ := h8 f (rp x) (hall f hH hx)
    obtain ⟨hcw, hρ⟩ := hT x rfl
    set c := C.vl x (f : C.F) with hcdef
    obtain ⟨hcu, hrdc⟩ := h3 c hcw
    have hunit : IsUnit (⟨τ, hτ⟩ : u) := by
      have := hloc
      refine (isUnit_map_iff rd (⟨τ, hτ⟩ : u)).1 ?_
      rw [hrdτ]
      exact (ne_zero_of_isUnif₁₀ (rp x) huy).isUnit
    obtain ⟨w, hw⟩ := hunit
    set g : u := ((w⁻¹ : uˣ) : u) * (f - ⟨_, hcu⟩) with hg
    have key : f = ⟨_, hcu⟩ + ⟨τ, hτ⟩ * g := by
      rw [hg, ← hw, Units.mul_inv_cancel_left]; abel
    have keyF : (f : C.F) = algebraMap Ω C.F c + τ * (g : C.F) := by
      have := congrArg (fun z : u => (z : C.F)) key
      simpa using this
    have keyR : rd f = algebraMap Ω C.F (C.vl (rp x) (rd f)) + τ' * rd g := by
      have := congrArg rd key
      rw [map_add, map_mul, hrdc, hrdτ, hρ] at this
      exact this
    have hsubF : (f : C.F) - algebraMap Ω C.F c = τ * (g : C.F) := by rw [keyF]; ring
    have hgx : (g : C.F) ∈ x.1 := by
      have hlt := valuation_sub_placeValue_lt_one₅ hc hux hx
      have hle := hux.2 _ hlt
      rw [hsubF, map_mul] at hle
      rw [← x.1.valuation_le_one_iff]
      refine le_of_mul_le_mul_left_of_ne_zero (B.Voc_unif_ne_zero x hux) ?_
      rw [mul_one]; exact hle
    have hgH : ∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (g : C.F) ∈ x'.1 := by
      intro x' hx' hne
      have hm : (f : C.F) - algebraMap Ω C.F c ∈ x'.1 := x'.1.sub_mem (hH x' hx' hne) (x'.2.1 c)
      rw [hsubF, ← x'.1.valuation_le_one_iff, map_mul, hval x' hx' hne, one_mul] at hm
      exact (x'.1.valuation_le_one_iff _).1 hm
    have hne0 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    rw [keyF, keyR, laurentCoeff_add hc hux, laurentCoeff_add hc huy, laurentCoeff_algebraMap hc hux,
      laurentCoeff_algebraMap hc huy, if_neg hne0, if_neg hne0, zero_add, zero_add,
      laurentCoeff_uniformizer_mul hc hux, laurentCoeff_uniformizer_mul hc huy, e]
    exact ih g hgH hgx

end Cv

end PadicSections.G.ThetaVarieties
