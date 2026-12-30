import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_mul_sub_pow_eq_add_sq_mul {R : Type} [CommRing R] (x e : R) (n : ℕ) :
    ∃ S : R, x * (x - e) ^ n = x ^ (n + 1) - (n : R) * e * x ^ n + e ^ 2 * S := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨(n : R) * x ^ n + S * (x - e), ?_⟩
    rw [pow_succ, ← mul_assoc, hS]; push_cast; ring

section val
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem place_valuation_algebraMap_eq_one₂₁ (V : B.HPlace Ω F) {a : Ω} (ha : a ≠ 0) :
    V.1.valuation (algebraMap Ω F a) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap Ω F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap Ω F a) * V.1.valuation (algebraMap Ω F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap Ω F a) < 1 := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this; exact lt_irrefl _ this

theorem place_valuation_algebraMap_le_one₇ (V : B.HPlace Ω F) (a : Ω) : V.1.valuation (algebraMap Ω F a) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 a)

theorem valuation_eq_one_of_valuation_sub_algebraMap_lt_one (V : B.HPlace Ω F) {f : F} {a : Ω} (ha : a ≠ 0)
    (h : V.1.valuation (f - algebraMap Ω F a) < 1) : V.1.valuation f = 1 := by
  have hc := place_valuation_algebraMap_eq_one₂₁ V ha
  have e : f = (f - algebraMap Ω F a) + algebraMap Ω F a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact h), hc]

theorem place_valuation_eq_of_isUnif {V : B.HPlace Ω F} {t t' : F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 _ ht.1) (ht.2 _ ht'.1)

end val

theorem specialization_eq_zero_of_inv_notMem {Ω : Type} [Field Ω] (s : Sp Ω) {q : Ω} (hq : q ∈ s.w) (hinv : q⁻¹ ∉ s.w) :
    s.ρ ⟨q, hq⟩ = 0 := by
  by_contra h
  haveI := s.loc
  have hu : IsUnit (⟨q, hq⟩ : s.w) := IsUnit.of_map s.ρ _ (isUnit_iff_ne_zero.2 h)
  obtain ⟨r, hr⟩ := hu.exists_right_inv
  have e : q * (r : Ω) = 1 := congrArg Subtype.val hr
  apply hinv
  rw [inv_eq_of_mul_eq_one_right e]; exact r.2

section rj
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {L0 : IntermediateField K Ω}
  {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem isUnit_of_reduction_ne_zero₂ (hRj : C.IsCurveReductionAlong L0 s u rd rp) (x : u) (hx : rd x ≠ 0) : IsUnit x := by
  haveI := hRj.2.1
  exact IsUnit.of_map rd x (isUnit_iff_ne_zero.2 hx)

theorem val_u (hRj : C.IsCurveReductionAlong L0 s u rd rp) (x : u) (hx : rd x ≠ 0) :
    u.valuation (x : C.F) = 1 :=
  (ValuationSubring.valuation_eq_one_iff u x).1 (isUnit_of_reduction_ne_zero₂ hRj x hx)

end rj

end PadicSections.G.ThetaVarieties
