import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem charP_of_charP_constants {k F : Type u} [Field k] [Field F] [Algebra k F] (q : ℕ) [CharP k q] :
    CharP F q :=
  charP_of_injective_algebraMap (algebraMap k F).injective q

theorem differential_pow_char₃ {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ} [CharP F q]
    (s : F) : dd (k := k) (s ^ q) = 0 := by
  show (KaehlerDifferential.D k F) (s ^ q) = 0
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem smul_differential_left_cancel {k F : Type u} [Field k] [Field F] [Algebra k F] {x : KaehlerDifferential k F}
    (hx : x ≠ 0) {a b : F} (h : a • x = b • x) : a = b := by
  have : (a - b) • x = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' hx

theorem valuation_le_zpow_of_pow_mul_le {k F : Type u} [Field k] [Field F] [Algebra k F] (hD : ValueZPowUniformizerOn k F)
    (V : HPlace k F) {t : F} (ht : IsUnif V t) {q : ℕ} (hq : 1 ≤ q) (x : F) (n m : ℤ)
    (hmn : (q : ℤ) * m ≤ n) (hx : V.1.valuation (x ^ q * t ^ (q - 1)) ≤ V.1.valuation t ^ n) :
    V.1.valuation x ≤ V.1.valuation t ^ m := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨e, he⟩ := hD V t ht x hx0
  have hne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 hne
  have h1 := ht.1
  rw [map_mul, map_pow, map_pow, he, ← zpow_natCast (V.1.valuation t ^ e), ← zpow_mul,
    ← zpow_natCast (V.1.valuation t) (q - 1), ← zpow_add₀ hne] at hx
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 hx
  push_cast [Nat.cast_sub hq] at h2
  have hme : m ≤ e := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have : (q : ℤ) * (e + 1) ≤ (q : ℤ) * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    nlinarith
  rw [he]
  exact zpow_le_zpow_right_of_le_one₀ h0 h1.le hme

theorem cartierDividesOrderImplication_holds (q : ℕ) : CartierDividesOrderImplication.{u} q := by
  intro hFrob hDisc hMin hChar k F _ _ _ _ _ hq hFF C hC V t ht h n m hmn hh
  obtain ⟨g, rfl⟩ := hFrob k F hq hFF V t ht h
  have hq1 : q - 1 < q := Nat.sub_lt hq.pos one_pos
  refine ⟨g ⟨q - 1, hq1⟩, hChar k F hq hFF C hC t g ⟨q - 1, hq1⟩ rfl, ?_⟩
  exact valuation_le_zpow_of_pow_mul_le (hDisc k F hq hFF) V ht hq.one_le _ n m hmn
    (hMin k F hq hFF V t ht g n hh ⟨q - 1, hq1⟩)

theorem cartierMapsBoundedPolesImplication_holds (q : ℕ) : CartierMapsBoundedPolesImplication.{u} q := by
  intro hOrd hSpan k F _ _ _ _ _ hq hFF C hC D ω hω
  have hS := hSpan k F hq hFF
  rw [hS] at hω ⊢
  intro V t ht
  obtain ⟨h, rfl, hh⟩ := hω V t ht
  obtain ⟨h', e1, e2⟩ := hOrd k F hq hFF C hC V t ht h (-(((q : ℤ) • D) V)) (-(D V))
    (by simp [Finsupp.smul_apply]) hh
  exact ⟨h', e1, e2⟩

theorem cartierExistsImplication_holds (q : ℕ) : CartierExistsImplication.{u} q := by
  intro hPl hDef k F _ _ _ _ _ hq hFF
  obtain ⟨V, t, ht⟩ := hPl k F hq hFF
  exact hDef k F hq hFF V t ht

theorem cartierSeriesImplication_holds (q : ℕ) : CartierSeriesImplication.{u} q := by
  intro hEx hUniq hDt k F _ _ _ _ _ hq hFF C hC V t ht ω a b ha hb
  obtain ⟨b', hb', hbq⟩ := hEx k F hq hFF C hC V t ht ω a ha
  obtain ⟨h1, e1, s1⟩ := hb
  obtain ⟨h2, e2, s2⟩ := hb'
  have h12 : h1 = h2 := smul_differential_left_cancel (hDt k F hq hFF V t ht) (e1.symm.trans e2)
  subst h12
  have hbb := hUniq k F hq hFF V t ht h1 b b' s1 s2
  subst hbb
  exact hbq

theorem dlogHolomorphicImplication_holds (q : ℕ) : DlogHolomorphicImplication.{u} q := by
  intro _hDisc hDer k F _ _ _ _ _ hq hFF f D hf hD
  have : CharP F q := charP_of_charP_constants (k := k) q
  apply Submodule.subset_span
  intro V t ht
  have hvt := Voc_unif_ne_zero V ht
  have htne : t ≠ 0 := fun h => hvt (by simp [h])
  have hsne : t ^ (D V) ≠ 0 := zpow_ne_zero _ htne
  have hvf : V.1.valuation f = V.1.valuation t ^ ((q : ℤ) * D V) := by
    rw [hD V t ht]; simp [Finsupp.smul_apply]
  have hvu : V.1.valuation (f * ((t ^ (D V)) ^ q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_pow, map_zpow₀, hvf, ← zpow_natCast, ← zpow_mul, mul_comm (D V),
      mul_inv_cancel₀ (zpow_ne_zero _ hvt)]
  obtain ⟨h', e1, e2⟩ := hDer k F hq hFF V t ht _ hvu.le
  have hsq : (t ^ (D V)) ^ q ≠ 0 := pow_ne_zero _ hsne
  have hfu : f = (t ^ (D V)) ^ q * (f * ((t ^ (D V)) ^ q)⁻¹) := by field_simp
  refine ⟨(f * ((t ^ (D V)) ^ q)⁻¹)⁻¹ * h', ?_, ?_⟩
  · have hdf : dd (k := k) f = (t ^ (D V)) ^ q • dd (k := k) (f * ((t ^ (D V)) ^ q)⁻¹) := by
      conv_lhs => rw [hfu]
      show (KaehlerDifferential.D k F) _ = _
      rw [Derivation.leibniz]
      have := differential_pow_char₃ (k := k) (q := q) (t ^ (D V))
      simp only [dd] at this
      rw [this, smul_zero, add_zero]
    rw [dlog, hdf, e1, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [map_mul, map_inv₀, hvu, inv_one, one_mul]
    simpa using e2

end Z
end PadicSections
