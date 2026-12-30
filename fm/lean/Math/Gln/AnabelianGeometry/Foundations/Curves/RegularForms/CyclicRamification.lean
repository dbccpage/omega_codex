import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.RamificationBound
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.V PadicSections.H Polynomial

theorem cyclicCoverRamification_unit {p l : ℕ} {k F E : Type} [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hF : IsFunField k F)
    (hE : IsFunField k E) (c : KummerCyclicCover (k := k) (F := F) l E) (W : HPlace k E) (e : ℤ)
    (he0 : 0 < e)
    (he : ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F E a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) :
    ((e.toNat : ℕ) : k) ≠ 0 := by
  obtain ⟨-, hU, hD, -⟩ := CBaseT_base k F hF
  obtain ⟨-, hU', hD', -, -, hdeg', -⟩ := CBaseT_base k E hE
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  set ι := algebraMap F E with hι
  set V := PlaceRestriction₄ (k := k) (F := F) W with hV
  have hy0 : c.y ≠ 0 := by
    intro h0
    have h1 : Algebra.adjoin F {c.y} ≤ ⊥ := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, h0]
      exact Subalgebra.zero_mem _
    rw [c.gen] at h1
    have h2 : (⊥ : Subalgebra F E) = ⊤ := le_antisymm bot_le h1
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one, c.deg] at h2
    exact hl.one_lt.ne' h2
  have hf0 : c.f ≠ 0 := by
    intro h0
    have := c.pow
    rw [h0, map_zero] at this
    exact hy0 (pow_eq_zero_iff hl.ne_zero |>.1 this)
  have hyo : (l : ℤ) * PlaceOrder₂ W c.y = e * PlaceOrder₂ V c.f := by
    rw [← placeOrder_pow hU' hD' hy0 l W, c.pow, he _ hf0]
  by_cases hdiv : (l : ℤ) ∣ PlaceOrder₂ V c.f
  · obtain ⟨m, hm⟩ := hdiv
    obtain ⟨t, ht⟩ := hU V
    have ht0 : t ≠ 0 := ne_zero_of_isUnif₁₄ ht
    set h := t ^ m with hh
    have hh0 : h ≠ 0 := zpow_ne_zero _ ht0
    have hιh : ι h ≠ 0 := (_root_.map_ne_zero _).2 hh0
    have hvt : V.1.valuation t ≠ 0 := ne_of_gt (isUnif_valuation_pos₃ ht)
    have hu1 : V.1.valuation (c.f / h ^ l) = 1 := by
      rw [map_div₀, map_pow, valuation_eq_zpow_placeOrder₂ hU hD hf0 V ht, hh, map_zpow₀, ← zpow_natCast,
        ← zpow_mul, hm, mul_comm (m : ℤ) (l : ℤ)]
      exact div_self (zpow_ne_zero _ hvt)
    have hu : W.1.valuation (ι (c.f / h ^ l)) = 1 := valuation_algebraMap_eq_one_of_comap₂ W.1 hu1
    have hz : (c.y / ι h) ^ l = ι (c.f / h ^ l) := by
      rw [div_pow, c.pow, map_div₀, map_pow]
    have hgen : ∀ x : E, ∃ q : F[X], x = aeval (c.y / ι h) q := by
      intro x
      have hx : x ∈ Algebra.adjoin F {c.y} := by rw [c.gen]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨q0, hq0⟩ := hx
      refine ⟨q0.comp (C h * X), ?_⟩
      rw [aeval_comp]
      have : aeval (c.y / ι h) (C h * X) = c.y := by
        rw [map_mul, aeval_C, aeval_X, ← hι]
        field_simp
      rw [this]
      exact hq0.symm
    obtain ⟨s, hs⟩ := hU' W
    obtain ⟨α, hα⟩ := exists_base_valuation_eq_uniformizer W (hdeg' W) hD' hl.pos hlk hz hu hgen hs
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hα
      exact ne_zero_of_isUnif₁₄ hs ((Valuation.zero_iff _).1 hα.symm)
    have hια : ι α ≠ 0 := (_root_.map_ne_zero _).2 hα0
    have ho : PlaceOrder₂ W (ι α) = 1 := by
      have e1 : W.1.valuation s ^ (1 : ℤ) = W.1.valuation s ^ PlaceOrder₂ W (ι α) := by
        rw [zpow_one, ← valuation_eq_zpow_placeOrder₂ hU' hD' hια W hs, hα]
      exact (zpow_right_injective₀ (isUnif_valuation_pos₃ hs) (ne_of_lt hs.1) e1).symm
    rw [he _ hα0] at ho
    have : e = 1 := Int.eq_one_of_mul_eq_one_right he0.le ho
    rw [this]
    simp
  · have hdvd : (l : ℤ) ∣ e := by
      have h1 : (l : ℤ) ∣ e * PlaceOrder₂ V c.f := ⟨_, hyo.symm⟩
      rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h1 with h | h
      · exact h
      · exact absurd h hdiv
    have hle : e.toNat ≤ l := by
      have := ramificationFactor_le_finrank hU' hD' W e.toNat (by
        intro a ha
        rw [Int.toNat_of_nonneg he0.le]
        exact he a ha)
      rwa [c.deg] at this
    have hge : (l : ℤ) ≤ e := Int.le_of_dvd he0 hdvd
    have : e.toNat = l := by omega
    rw [this]
    exact hlk

end G
end PadicSections
