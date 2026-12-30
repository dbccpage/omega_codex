import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
noncomputable section
open Classical
namespace PadicSections.G.UniformizerUnderAutomorphism
open PadicSections.B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem lt_one_iff (W : HPlace k L) {x : L} (hx : x ≠ 0) : W.1.valuation x < 1 ↔ x⁻¹ ∉ W.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.1.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [one_lt_inv₀ h0]

theorem le_iff (W : HPlace k L) {a b : L} (hb : b ≠ 0) :
    W.1.valuation a ≤ W.1.valuation b ↔ a * b⁻¹ ∈ W.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv]
  have h0 : 0 < W.1.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  rw [div_le_one₀ h0]

theorem unif_ne (W : HPlace k L) {s : L} (hs : IsUnif W s) : s ≠ 0 := by
  intro h; exact Voc_unif_ne_zero W hs (by rw [h, map_zero])

theorem unif_eq (W : HPlace k L) {s s' : L} (hs : IsUnif W s) (hs' : IsUnif W s') :
    W.1.valuation s = W.1.valuation s' := le_antisymm (hs'.2 s hs.1) (hs.2 s' hs'.1)

theorem unif_map (W : HPlace k L) (σ : L ≃+* L) (hσ : ∀ x, σ x ∈ W.1 ↔ x ∈ W.1) {s : L}
    (hs : IsUnif W s) : IsUnif W (σ s) := by
  have hs0 := unif_ne W hs
  have hσs0 : σ s ≠ 0 := (map_ne_zero σ).2 hs0
  refine ⟨?_, fun a ha => ?_⟩
  · rw [lt_one_iff W hσs0, ← map_inv₀, hσ, ← lt_one_iff W hs0]; exact hs.1
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hb0 : σ.symm a ≠ 0 := (map_ne_zero σ.symm).2 ha0
    have hb : W.1.valuation (σ.symm a) < 1 := by
      rw [lt_one_iff W hb0, ← hσ, map_inv₀, RingEquiv.apply_symm_apply, ← lt_one_iff W ha0]
      exact ha
    have h1 := (le_iff W hs0).1 (hs.2 _ hb)
    rw [← hσ, map_mul, map_inv₀, RingEquiv.apply_symm_apply] at h1
    exact (le_iff W hσs0).2 h1

theorem inL_single_iff (W : HPlace k L) (m : ℤ) (hunif : ∀ Q : HPlace k L, ∃ s : L, IsUnif Q s)
    {t' : L} (ht' : IsUnif W t') (h : L) :
    InL (Finsupp.single W m) h ↔
      (∀ Q : HPlace k L, Q ≠ W → h ∈ Q.1) ∧ W.1.valuation h ≤ W.1.valuation t' ^ (-m) := by
  constructor
  · intro hL
    refine ⟨fun Q hQ => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hunif Q
      have := hL Q s hs
      rw [Finsupp.single_apply, if_neg (Ne.symm hQ), neg_zero, zpow_zero] at this
      exact (ValuationSubring.valuation_le_one_iff _ _).1 this
    · have := hL W t' ht'
      rwa [Finsupp.single_eq_same] at this
  · rintro ⟨h1, h2⟩ Q s hs
    by_cases hQ : Q = W
    · subst hQ
      rw [Finsupp.single_eq_same, unif_eq Q hs ht']; exact h2
    · rw [Finsupp.single_apply, if_neg (Ne.symm hQ), neg_zero, zpow_zero]
      exact (ValuationSubring.valuation_le_one_iff _ _).2 (h1 Q hQ)

end PadicSections.G.UniformizerUnderAutomorphism
