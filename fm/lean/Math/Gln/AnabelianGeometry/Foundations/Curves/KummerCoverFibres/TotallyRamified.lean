import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Unramified

namespace PadicSections
namespace G

open PadicSections.B

theorem false_of_mul_prime_eq_one_or_neg_one {l : ℕ} (hl : l.Prime) {s : ℤ} (hs : s = 1 ∨ s = -1) {n : ℤ}
    (h : n * l = s) : False := by
  have hd : (l : ℤ) ∣ 1 := by
    rcases hs with rfl | rfl
    · exact ⟨n, by rw [← h]; ring⟩
    · exact ⟨-n, by linear_combination h⟩
  have := Int.eq_one_of_dvd_one (by positivity) hd
  exact hl.one_lt.ne' (by exact_mod_cast this)

theorem eq_of_mul_add_mul_eq_of_lt_prime {l : ℕ} (hl : l.Prime) {s : ℤ} (hs : s = 1 ∨ s = -1) {e a : ℤ} (he : e ≠ 0)
    (hae : a * l = e * s) {i j : ℕ} (hi : i < l) (hj : j < l) {ni nj : ℤ}
    (h : e * ni + a * i = e * nj + a * j) : i = j := by
  have h2 : e * (ni * l + s * i) = e * (nj * l + s * j) := by
    linear_combination (l : ℤ) * h + ((j : ℤ) - i) * hae
  have h3 := mul_left_cancel₀ he h2
  have h4 : (l : ℤ) ∣ ((j : ℤ) - i) := by
    rcases hs with rfl | rfl
    · exact ⟨ni - nj, by linear_combination -h3⟩
    · exact ⟨nj - ni, by linear_combination h3⟩
  have h5 : |((j : ℤ) - i)| < l := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h4 h5
  omega

theorem eq_prime_of_mul_eq_of_bezout {l : ℕ} (hl : l.Prime) {s : ℤ} (hs : s = 1 ∨ s = -1) {e a : ℤ} (he : 0 < e)
    (hae : a * l = e * s) {n : ℤ} {j : ℕ} (h1 : e * n + a * j = 1) : e = l ∧ a = s := by
  have hdvd : e ∣ (l : ℤ) := ⟨n * l + s * j, by linear_combination -(l : ℤ) * h1 + (j : ℤ) * hae⟩
  have hn : e.natAbs ∣ l := by
    have := Int.natAbs_dvd_natAbs.2 hdvd
    simpa using this
  have hee : (e.natAbs : ℤ) = e := Int.natAbs_of_nonneg he.le
  rcases hl.eq_one_or_self_of_dvd _ hn with h | h
  · rw [h] at hee
    exact (false_of_mul_prime_eq_one_or_neg_one hl hs (n := a) (by rw [hae, ← hee]; ring)).elim
  · rw [h] at hee
    refine ⟨hee.symm, ?_⟩
    have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [← hee] at hae
    exact mul_right_cancel₀ hl0 (by rw [hae]; ring)


variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

theorem kummer_totallyRamified_valuation_eq (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hdiv₁ : ∀ x : F₁, x ≠ 0 → ∃ D : HDiv k F₁, IsDivOf k F₁ x D)
    {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {l : ℕ} (hl : l.Prime) {f : F} {y : F₁}
    (hy : y ^ l = algebraMap F F₁ f) (hdim : Module.finrank F F₁ = l) {t : F} {t₁ : F₁}
    (ht : IsUnif V t) (ht₁ : IsUnif W t₁) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hf : V.1.valuation f = V.1.valuation t ^ s) :
    W.1.valuation (algebraMap F F₁ t) = W.1.valuation t₁ ^ (l : ℤ) ∧
      W.1.valuation y = W.1.valuation t₁ ^ s := by
  classical
  set γ := W.1.valuation t₁ with hγ
  have hγ0 : γ ≠ 0 := Voc_unif_ne_zero W ht₁
  have hγ1 : γ < 1 := ht₁.1
  have hγpos : 0 < γ := zero_lt_iff.2 hγ0
  have hanti := zpow_right_strictAnti₀ hγpos hγ1
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  obtain ⟨Dt, hDt⟩ := hdiv₁ _ ((_root_.map_ne_zero (algebraMap F F₁)).2 ht0)
  set e := Dt W
  have het : W.1.valuation (algebraMap F F₁ t) = γ ^ e := hDt W t₁ ht₁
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
  have hepos : 0 < e := by
    have h1 := (valuation_lt_one_iff_of_liesOver hO ht0).1 ht.1
    rw [het, ← zpow_zero γ] at h1
    exact hanti.lt_iff_gt.1 h1
  have hae : a * l = e * s := by
    have h1 := valuation_algebraMap_eq_zpow_of_liesOver hO ht hf
    rw [← hy, map_pow, hay, het, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
    exact hanti.injective h1
  have hf' : ∀ b : F, b ^ l ≠ f := by
    intro b hb
    have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hb; exact hf0 hb.symm
    obtain ⟨Db, hDb⟩ := hdiv b hb0
    have h1 := hDb V t ht
    rw [← hb, map_pow, h1, ← zpow_natCast, ← zpow_mul] at hf
    exact false_of_mul_prime_eq_one_or_neg_one hl hs (valuation_unif_zpow_inj₂ ht hf)
  obtain ⟨g, hg⟩ := kummer_exists_eq_sum_mul_pow hl hy hf' hdim t₁
  let nf : ℕ → ℤ := fun i => if h : g i = 0 then 0 else (Classical.choose (hdiv (g i) h)) V
  have hnf : ∀ i, g i ≠ 0 → V.1.valuation (g i) = V.1.valuation t ^ nf i := by
    intro i hi
    simp only [nf, dif_neg hi]
    exact Classical.choose_spec (hdiv (g i) hi) V t ht
  let term : ℕ → F₁ := fun i => algebraMap F F₁ (g i) * y ^ i
  have hterm : ∀ i, g i ≠ 0 → W.1.valuation (term i) = γ ^ (e * nf i + a * i) := by
    intro i hi
    simp only [term, map_mul, map_pow, valuation_algebraMap_eq_zpow_of_liesOver hO ht (hnf i hi), het, hay]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ0]
  set S := (Finset.range l).filter (fun i => g i ≠ 0)
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : t₁ = 0 := by
      rw [hg]; refine Finset.sum_eq_zero fun i hi => ?_
      have := hne hi; push_neg at this; simp [this]
    exact PadicSections.H.uniformizer_ne_zero₇ ht₁ this
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image (fun i => W.1.valuation (term i)) hSne
  have hjS' := Finset.mem_filter.1 hjS
  have hjl : j < l := Finset.mem_range.1 hjS'.1
  have hsum : W.1.valuation t₁ = W.1.valuation (term j) := by
    rw [hg]
    refine Valuation.map_sum_eq_of_lt _ hjS'.1 fun i hi => ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    have hil : i < l := Finset.mem_range.1 hi.1
    by_cases hgi : g i = 0
    · simp only [term, hgi, map_zero, zero_mul]
      rw [hterm j hjS'.2]; exact zpow_pos hγpos _
    · have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi.1, hgi⟩
      refine lt_of_le_of_ne (hjmax i hiS) fun heq => hi.2 ?_
      rw [hterm i hgi, hterm j hjS'.2] at heq
      exact eq_of_mul_add_mul_eq_of_lt_prime hl hs hepos.ne' hae hil hjl (hanti.injective heq)
  have h1 : e * nf j + a * j = 1 := by
    rw [hterm j hjS'.2, ← hγ] at hsum
    conv_lhs at hsum => rw [← zpow_one γ]
    exact (hanti.injective hsum).symm
  obtain ⟨he1, ha1⟩ := eq_prime_of_mul_eq_of_bezout hl hs hepos hae h1
  exact ⟨by rw [het, he1], by rw [hay, ha1]⟩

end G
end PadicSections
