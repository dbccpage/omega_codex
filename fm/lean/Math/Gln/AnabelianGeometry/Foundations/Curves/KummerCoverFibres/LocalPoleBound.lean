import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.TotallyRamified

namespace PadicSections
namespace G

open PadicSections.B

theorem nonneg_and_one_le_of_min_le_mul_add_mul {l : ℕ} (hl : 2 ≤ l) {e a s n : ℤ} {i : ℕ} (he : 0 < e)
    (hae : a * l = e * s) (hs : s = -1 ∨ s = 0 ∨ s = 1) (hi : i < l)
    (h : min 0 a ≤ e * n + a * i) : 0 ≤ n ∧ (2 ≤ i → a < 0 → 1 ≤ n) := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  have hi' : (i : ℤ) < l := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  rcases hs with rfl | rfl | rfl
  · have ha : a < 0 := by
      by_contra hc; push Not at hc; nlinarith
    rw [min_eq_right ha.le] at h
    have h2 : e * (-1) ≤ e * (n * l - i) := by nlinarith
    have h3 : (-1 : ℤ) ≤ n * l - i := le_of_mul_le_mul_left h2 he
    refine ⟨?_, fun h2i _ => ?_⟩
    · by_contra hc; push Not at hc; nlinarith
    · have : (2 : ℤ) ≤ i := by exact_mod_cast h2i
      by_contra hc; push Not at hc; nlinarith
  · have ha : a = 0 := by
      have : a * l = 0 := by rw [hae]; ring
      rcases mul_eq_zero.1 this with h1 | h1
      · exact h1
      · omega
    subst ha
    simp only [min_self, zero_mul, add_zero] at h
    refine ⟨?_, fun _ h => absurd h (lt_irrefl 0)⟩
    by_contra hc; push Not at hc; nlinarith
  · have ha : 0 < a := by
      by_contra hc; push Not at hc; nlinarith
    rw [min_eq_left ha.le] at h
    have h2 : e * 0 ≤ e * (n * l + i) := by nlinarith
    have h3 : (0 : ℤ) ≤ n * l + i := le_of_mul_le_mul_left h2 he
    refine ⟨?_, fun _ h => absurd h (not_lt.2 ha.le)⟩
    by_contra hc; push Not at hc; nlinarith


variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
  [IsScalarTower k F F₁]

theorem valuation_coeff_le_one_of_mul_pow_le_max (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hu₁ : ∀ W : HPlace k F₁, ∃ t : F₁, IsUnif W t)
    (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hdiv₁ : ∀ x : F₁, x ≠ 0 → ∃ D : HDiv k F₁, IsDivOf k F₁ x D)
    {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {E : HDiv k F} (hE : IsDivOf k F f E)
    (hred : IsReducedDivisor E) {g : F} {i : ℕ} (hi : i < l)
    (hb : ∀ W : HPlace k F₁, W.1.valuation (algebraMap F F₁ g * y ^ i) ≤ max 1 (W.1.valuation y))
    (W : HPlace k F₁) :
    W.1.valuation (algebraMap F F₁ g) ≤ 1 ∧
      (2 ≤ i → 1 < W.1.valuation y → W.1.valuation (algebraMap F F₁ g) < 1) := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hne := PadicSections.H.kummer_place_comap_ne_top W hl.pos hy hadj
  set V := PadicSections.H.PlaceTrace W hne
  have hO : PlaceLiesOver₂ W V := fun x => Iff.rfl
  obtain ⟨t, ht⟩ := hu V
  obtain ⟨t₁, ht₁⟩ := hu₁ W
  set γ := W.1.valuation t₁ with hγ
  have hγ0 : γ ≠ 0 := Voc_unif_ne_zero W ht₁
  have hγpos : 0 < γ := zero_lt_iff.2 hγ0
  have hanti := zpow_right_strictAnti₀ hγpos ht₁.1
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  obtain ⟨Dt, hDt⟩ := hdiv₁ _ ((_root_.map_ne_zero (algebraMap F F₁)).2 ht0)
  set e := Dt W
  have het : W.1.valuation (algebraMap F F₁ t) = γ ^ e := hDt W t₁ ht₁
  have hepos : 0 < e := by
    have h1 := (valuation_lt_one_iff_of_liesOver hO ht0).1 ht.1
    rw [het, ← zpow_zero γ] at h1
    exact hanti.lt_iff_gt.1 h1
  have hf := hE V t ht
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) hf.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hy
    exact hf0 ((_root_.map_eq_zero_iff _ (algebraMap F F₁).injective).1 hy.symm)
  obtain ⟨Dy, hDy⟩ := hdiv₁ y hy0
  set a := Dy W
  have hay : W.1.valuation y = γ ^ a := hDy W t₁ ht₁
  have hae : a * l = e * E V := by
    have h1 := valuation_algebraMap_eq_zpow_of_liesOver hO ht hf
    rw [← hy, map_pow, hay, het, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
    exact hanti.injective h1
  have hs : E V = -1 ∨ E V = 0 ∨ E V = 1 := hred V
  obtain ⟨Dg, hDg⟩ := hdiv g hg0
  set n := Dg V
  have hg : W.1.valuation (algebraMap F F₁ g) = γ ^ (e * n) := by
    rw [valuation_algebraMap_eq_zpow_of_liesOver hO ht (hDg V t ht), het, ← zpow_mul]
  have hbW := hb W
  rw [map_mul, map_pow, hg, hay, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hγ0] at hbW
  have hmax : max 1 (γ ^ a) = γ ^ (min 0 a) := by
    rcases le_total 0 a with h | h
    · rw [min_eq_left h, zpow_zero, max_eq_left]
      rw [← zpow_zero γ]; exact (zpow_right_strictAnti₀ hγpos ht₁.1).antitone h
    · rw [min_eq_right h, max_eq_right]
      rw [← zpow_zero γ]; exact (zpow_right_strictAnti₀ hγpos ht₁.1).antitone h
  rw [hmax, hanti.le_iff_ge] at hbW
  obtain ⟨hn0, hn1⟩ := nonneg_and_one_le_of_min_le_mul_add_mul hl.two_le hepos hae hs hi hbW
  refine ⟨?_, fun h2 hp => ?_⟩
  · rw [hg, ← zpow_zero γ]
    exact hanti.antitone (by positivity)
  · have ha : a < 0 := by
      rw [hay, ← zpow_zero γ] at hp
      exact hanti.lt_iff_gt.1 hp
    have := hn1 h2 ha
    rw [hg, ← zpow_zero γ]
    exact hanti (by nlinarith)

end G
end PadicSections
