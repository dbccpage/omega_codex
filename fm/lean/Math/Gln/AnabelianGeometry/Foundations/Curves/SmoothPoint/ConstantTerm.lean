import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.ValuationSmallElements
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem decomp (Y w : F) (t s : k) {b : F} (hb : b ∈ Algebra.adjoin k ({Y, w} : Set F)) :
    ∃ c : k, ∃ A ∈ Algebra.adjoin k ({Y, w} : Set F), ∃ C ∈ Algebra.adjoin k ({Y, w} : Set F),
      b = algebraMap k F c + (Y - algebraMap k F t) * A + (w - algebraMap k F s) * C := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨t, 1, Subalgebra.one_mem _, 0, Subalgebra.zero_mem _, by ring⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨s, 0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by ring⟩
  | algebraMap r => exact ⟨r, 0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by ring⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c1, A1, hA1, C1, hC1, e1⟩ := ihx
    obtain ⟨c2, A2, hA2, C2, hC2, e2⟩ := ihy
    exact ⟨c1 + c2, A1 + A2, Subalgebra.add_mem _ hA1 hA2, C1 + C2, Subalgebra.add_mem _ hC1 hC2,
      by rw [e1, e2, map_add]; ring⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨c1, A1, hA1, C1, hC1, e1⟩ := ihx
    obtain ⟨c2, A2, hA2, C2, hC2, e2⟩ := ihy
    refine ⟨c1 * c2, algebraMap k F c1 * A2 + A1 * y, ?_, algebraMap k F c1 * C2 + C1 * y, ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hA2)
        (Subalgebra.mul_mem _ hA1 hy)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hC2)
        (Subalgebra.mul_mem _ hC1 hy)
    · rw [map_mul]
      linear_combination y * e1 + (algebraMap k F c1) * e2

theorem le_one_of_val {V : HPlace k F} {f : F} {c : k} (h : Val V f c) : f ∈ V.1 := by
  have h1 : f - algebraMap k F c ∈ V.1 := (V.1.valuation_le_one_iff _).1 (le_of_lt h)
  have := V.1.add_mem _ _ h1 (V.2.1 c)
  simpa using this

theorem adj_le {V : HPlace k F} {Y w : F} {t s : k} (hY : Val V Y t) (hw : Val V w s) {b : F}
    (hb : b ∈ Algebra.adjoin k ({Y, w} : Set F)) : b ∈ V.1 := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact le_one_of_val hY
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact le_one_of_val hw
  | algebraMap r => exact V.2.1 r
  | add x y _ _ ihx ihy => exact V.1.add_mem _ _ ihx ihy
  | mul x y _ _ ihx ihy => exact V.1.mul_mem _ _ ihx ihy

theorem const_eq_zero {V : HPlace k F} {c : k} (h : V.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  have h1 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h2 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at h3; exact lt_irrefl _ h3

theorem small {V : HPlace k F} {Y w : F} {t s : k} (hY : Val V Y t) (hw : Val V w s) {A C : F}
    (hA : A ∈ V.1) (hC : C ∈ V.1) :
    V.1.valuation ((Y - algebraMap k F t) * A + (w - algebraMap k F s) * C) < 1 := by
  have hA' := (V.1.valuation_le_one_iff _).2 hA
  have hC' := (V.1.valuation_le_one_iff _).2 hC
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hA') hY
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hC') hw

theorem small_iff {V : HPlace k F} {Y w : F} {t s : k} (hY : Val V Y t) (hw : Val V w s) {b : F}
    (c : k) {A C : F} (hA : A ∈ Algebra.adjoin k ({Y, w} : Set F)) (hC : C ∈ Algebra.adjoin k ({Y, w} : Set F))
    (e : b = algebraMap k F c + (Y - algebraMap k F t) * A + (w - algebraMap k F s) * C) :
    V.1.valuation b < 1 ↔ c = 0 := by
  have hu := small hY hw (adj_le hY hw hA) (adj_le hY hw hC)
  constructor
  · intro hb
    apply const_eq_zero (V := V)
    have : algebraMap k F c = b - ((Y - algebraMap k F t) * A + (w - algebraMap k F s) * C) := by
      rw [e]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hu)
  · rintro rfl
    rw [e, map_zero, zero_add]; exact hu

end PadicSections.G.ArtinSchreierPicard.ValuationSmallElements
