import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.PlacePushforward

open PadicSections.B

variable {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra Ω A] [Algebra Ω B]

def placeImage₂ (e : A ≃+* B) (V : HPlace Ω A) (he : ∀ c : Ω, e.symm (algebraMap Ω B c) ∈ V.1) :
    HPlace Ω B :=
  ⟨V.1.comap e.symm.toRingHom, fun c => he c, fun h => V.2.2 (by
    rw [eq_top_iff]
    intro a _
    have : e a ∈ V.1.comap e.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    simpa using this)⟩

theorem mem_push (e : A ≃+* B) (V : HPlace Ω A) (he) (y : B) :
    y ∈ (placeImage₂ e V he).1 ↔ e.symm y ∈ V.1 := Iff.rfl

theorem lt_one_iff' {F : Type} [Field F] (V : ValuationSubring F) (a : F) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      intro hinv
      have h1 := (V.valuation_le_one_iff _).2 hinv
      rw [map_inv₀] at h1
      have hne : V.valuation a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha
      exact absurd ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h1) (not_le.2 h)
  · rintro (h | h)
    · rw [h, map_zero]; exact zero_lt_one
    · have h1 : ¬ V.valuation a⁻¹ ≤ 1 := fun h' => h ((V.valuation_le_one_iff _).1 h')
      rw [map_inv₀, not_le] at h1
      have ha : a ≠ 0 := fun h0 => by rw [h0, inv_zero] at h; exact h V.zero_mem
      have hne : V.valuation a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha
      exact (one_lt_inv₀ (zero_lt_iff.2 hne)).1 h1

theorem le_iff' {F : Type} [Field F] (V : ValuationSubring F) (a b : F) :
    V.valuation a ≤ V.valuation b ↔ (b = 0 → a = 0) ∧ (b ≠ 0 → a / b ∈ V) := by
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hb, map_zero, le_zero_iff, map_eq_zero] at h; exact h
    · rw [← V.valuation_le_one_iff, map_div₀]
      have hne : V.valuation b ≠ 0 := by rw [Ne, map_eq_zero]; exact hb
      exact (div_le_one₀ (zero_lt_iff.2 hne)).2 h
  · rintro ⟨h1, h2⟩
    by_cases hb : b = 0
    · rw [h1 hb, hb]
    · have := (V.valuation_le_one_iff _).2 (h2 hb)
      rw [map_div₀] at this
      have hne : V.valuation b ≠ 0 := by rw [Ne, map_eq_zero]; exact hb
      exact (div_le_one₀ (zero_lt_iff.2 hne)).1 this

theorem push_lt_one (e : A ≃+* B) (V : HPlace Ω A) (he) (y : B) :
    (placeImage₂ e V he).1.valuation y < 1 ↔ V.1.valuation (e.symm y) < 1 := by
  rw [lt_one_iff', lt_one_iff', mem_push, map_inv₀, map_eq_zero]

theorem push_le (e : A ≃+* B) (V : HPlace Ω A) (he) (y z : B) :
    (placeImage₂ e V he).1.valuation y ≤ (placeImage₂ e V he).1.valuation z ↔
      V.1.valuation (e.symm y) ≤ V.1.valuation (e.symm z) := by
  rw [le_iff', le_iff', mem_push, map_div₀]
  simp only [map_eq_zero, ne_eq]

theorem push_unif (e : A ≃+* B) (V : HPlace Ω A) (he) (t : B) :
    IsUnif (placeImage₂ e V he) t ↔ IsUnif V (e.symm t) := by
  unfold IsUnif
  rw [push_lt_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    have := h2 (e a) (by rw [push_lt_one, RingEquiv.symm_apply_apply]; exact ha)
    rwa [push_le, RingEquiv.symm_apply_apply] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    rw [push_lt_one] at ha
    rw [push_le]
    exact h2 _ ha

end PadicSections.G.PlacePushforward
