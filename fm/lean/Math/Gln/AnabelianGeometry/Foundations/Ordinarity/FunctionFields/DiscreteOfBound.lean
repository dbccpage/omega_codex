import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

section grp
variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

private lemma anti_zpow (τ : G) (hτ : τ < 1) {m n : ℤ} (h : m ≤ n) : τ ^ n ≤ τ ^ m := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  subst hk
  rw [zpow_add, zpow_natCast]
  exact mul_le_of_le_one_right' (Left.pow_le_one_of_le hτ.le k)

private lemma zpow_lt_zpow_of_lt_one_of_lt₂ (τ : G) (hτ : τ < 1) {m n : ℤ} (h : m < n) : τ ^ n < τ ^ m := by
  obtain ⟨k, hk⟩ := Int.le.dest (Int.add_one_le_iff.mpr h)
  rw [← hk, add_assoc, zpow_add, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
  exact mul_lt_of_lt_one_right' _ (Left.pow_lt_one_of_lt hτ (by omega))

private lemma key (τ g : G) (hτ : τ < 1) (hmax : ∀ x : G, x < 1 → x ≤ τ) (J : ℕ) (hJ : J ≠ 0)
    (M : ℤ) (hg : g ^ J = τ ^ M) : ∃ s : ℤ, g = τ ^ s := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hup : g ≤ τ ^ (min M 0) := by
    rcases le_or_gt 1 g with h1 | h1
    · calc g ≤ g ^ (J' + 1) := le_self_pow h1 (by omega)
        _ = τ ^ M := hg
        _ ≤ τ ^ (min M 0) := anti_zpow τ hτ (min_le_left _ _)
    · calc g ≤ 1 := h1.le
        _ = τ ^ (0 : ℤ) := (zpow_zero τ).symm
        _ ≤ τ ^ (min M 0) := anti_zpow τ hτ (min_le_right _ _)
  have hlow : τ ^ (max M 0 + 1) < g := by
    rcases le_or_gt 1 g with h1 | h1
    · calc τ ^ (max M 0 + 1) < τ ^ (0 : ℤ) := zpow_lt_zpow_of_lt_one_of_lt₂ τ hτ (by omega)
        _ = 1 := zpow_zero τ
        _ ≤ g := h1
    · calc τ ^ (max M 0 + 1) < τ ^ M := zpow_lt_zpow_of_lt_one_of_lt₂ τ hτ (by omega)
        _ = g ^ (J' + 1) := hg.symm
        _ = g ^ J' * g := pow_succ g J'
        _ ≤ g := mul_le_of_le_one_left' (Left.pow_le_one_of_le h1.le J')
  obtain ⟨s, hs, hsmax⟩ := Int.exists_greatest_of_bdd (P := fun z : ℤ => g ≤ τ ^ z)
    ⟨max M 0, fun z hz => by
      by_contra hc
      have := anti_zpow τ hτ (show max M 0 + 1 ≤ z by omega)
      exact absurd (hz.trans this) (not_le.mpr hlow)⟩ ⟨_, hup⟩
  refine ⟨s, ?_⟩
  have hlt : τ ^ (s + 1) < g := by
    by_contra hc
    exact absurd (hsmax (s + 1) (not_lt.mp hc)) (by omega)
  set e := g * (τ ^ s)⁻¹ with he
  have he1 : e ≤ 1 := by rw [he]; exact mul_inv_le_one_iff.mpr hs
  have het : τ < e := by
    rw [he, lt_mul_inv_iff_mul_lt, mul_comm, ← zpow_add_one]
    exact hlt
  have he2 : e = 1 := by
    by_contra hne
    exact absurd (hmax e (lt_of_le_of_ne he1 hne)) (not_le.mpr het)
  exact mul_inv_eq_one.mp (he ▸ he2)
private lemma cls (α x y : G) (hα : α < 1) (hx : α ≤ x) (hx1 : x < 1) (hy : α ≤ y)
    (hy1 : y < 1) (n : ℤ) (h : x = y * α ^ n) : x = y := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · exfalso
    have h1 : α ^ (n + 1) ≤ x := calc
      α ^ (n + 1) = α * α ^ n := by rw [zpow_add_one, mul_comm]
      _ ≤ y * α ^ n := mul_le_mul_left hy _
      _ = x := h.symm
    have h2 : (1 : G) ≤ α ^ (n + 1) := by rw [← zpow_zero α]; exact anti_zpow α hα (by omega)
    exact absurd (h2.trans h1) (not_le.mpr hx1)
  · rw [h, hn, zpow_zero, mul_one]
  · exfalso
    have h3 : y * α ^ n < α := calc
      y * α ^ n < 1 * α ^ n := mul_lt_mul_left hy1 _
      _ = α ^ n := one_mul _
      _ ≤ α ^ (1 : ℤ) := anti_zpow α hα (by omega)
      _ = α := zpow_one α
    exact absurd hx (not_le.mpr (h ▸ h3))

private lemma ne_one_zpow (τ : G) (hτ : τ < 1) (j : ℤ) (hj : j ≠ 0) : τ ^ j ≠ 1 := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact ne_of_gt (by simpa using zpow_lt_zpow_of_lt_one_of_lt₂ τ hτ h)
  · exact ne_of_lt (by simpa using zpow_lt_zpow_of_lt_one_of_lt₂ τ hτ h)

private lemma comb (α τ g : G) (hτ : τ < 1) (j1 n1 : ℤ) (hj1 : j1 ≠ 0) (h1 : g ^ j1 = α ^ n1)
    (j2 n2 : ℤ) (hj2 : j2 ≠ 0) (h2 : τ ^ j2 = α ^ n2) : ∃ J : ℕ, J ≠ 0 ∧ ∃ M : ℤ, g ^ J = τ ^ M := by
  have hn2 : n2 ≠ 0 := by
    rintro rfl
    exact ne_one_zpow τ hτ j2 hj2 (by rw [h2, zpow_zero])
  have hE : g ^ (j1 * n2) = τ ^ (j2 * n1) := by
    rw [zpow_mul, h1, ← zpow_mul, mul_comm n1, zpow_mul, ← h2, ← zpow_mul]
  refine ⟨(j1 * n2).natAbs, by simp [hj1, hn2], ?_⟩
  rcases le_or_gt 0 (j1 * n2) with h | h
  · refine ⟨j2 * n1, ?_⟩
    rw [← zpow_natCast, Int.natAbs_of_nonneg h, hE]
  · refine ⟨-(j2 * n1), ?_⟩
    rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos h.le, zpow_neg, hE, zpow_neg]
end grp

theorem discreteOfCosetBoundUnconditional_holds (q : ℕ) : DiscreteOfCosetBoundUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF V a N ha0 ha1 hb
  classical
  have hva0 : V.1.valuation a ≠ 0 := (Valuation.ne_zero_iff V.1.valuation).mpr ha0
  have hfin : (Set.Ico (V.1.valuation a) 1).Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    let e : Fin (N + 1) ≃ T := (T.equivFinOfCardEq hTc).symm
    choose y hy using fun i : Fin (N + 1) => V.1.valuation_surjective ((e i : T) : V.1.ValueGroup)
    have hyS : ∀ i, V.1.valuation (y i) ∈ Set.Ico (V.1.valuation a) 1 := fun i => by
      rw [hy i]; exact hTS (e i).2
    have hne : ∀ i, y i ≠ 0 := fun i h0 => by
      have h := (hyS i).1
      rw [h0, map_zero] at h
      exact hva0 (le_antisymm h zero_le)
    have := hb (N + 1) y hne (fun i j hij n hn => by
      apply hij
      have hyi := (Valuation.ne_zero_iff V.1.valuation).mpr (hne i)
      have hyj := (Valuation.ne_zero_iff V.1.valuation).mpr (hne j)
      obtain ⟨xu, hxu⟩ := isUnit_iff_ne_zero.mpr hyi
      obtain ⟨yu, hyu⟩ := isUnit_iff_ne_zero.mpr hyj
      obtain ⟨au, hau⟩ := isUnit_iff_ne_zero.mpr hva0
      have hSi := hyS i
      have hSj := hyS j
      rw [← hxu, ← hau] at hSi
      rw [← hyu, ← hau] at hSj
      rw [← hxu, ← hyu, ← hau, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, Units.val_inj] at hn
      have hα : au < 1 := by rw [← Units.val_lt_val, hau, Units.val_one]; exact ha1
      have hc := cls au xu yu hα (Units.val_le_val.mp hSi.1) (by rw [← Units.val_lt_val, Units.val_one]; exact hSi.2)
        (Units.val_le_val.mp hSj.1) (by rw [← Units.val_lt_val, Units.val_one]; exact hSj.2) n hn
      have : V.1.valuation (y i) = V.1.valuation (y j) := by rw [← hxu, ← hyu, hc]
      rw [hy i, hy j] at this
      exact e.injective (Subtype.ext this))
    omega
  obtain ⟨γ, hγS, hγmax⟩ := Set.exists_max_image _ id hfin ⟨V.1.valuation a, le_rfl, ha1⟩
  obtain ⟨t, ht⟩ := V.1.valuation_surjective γ
  have hunif : IsUnif V t := by
    refine ⟨by rw [ht]; exact hγS.2, fun b hb1 => ?_⟩
    rw [ht]
    rcases le_or_gt (V.1.valuation a) (V.1.valuation b) with h | h
    · exact hγmax _ ⟨h, hb1⟩
    · exact h.le.trans hγS.1
  have hpig : ∀ h : F, h ≠ 0 → ∃ j : ℤ, j ≠ 0 ∧ ∃ n : ℤ,
      V.1.valuation h ^ j = V.1.valuation a ^ n := by
    intro h hh
    by_contra H
    push_neg at H
    have hvh := (Valuation.ne_zero_iff V.1.valuation).mpr hh
    have := hb (N + 1) (fun i => h ^ ((i : ℕ) + 1)) (fun i => pow_ne_zero _ hh) (fun i j hij n hn => by
      apply H ((i : ℤ) - (j : ℤ)) (by
          intro h0; apply hij; ext; omega) n
      simp only [map_pow] at hn
      have e1 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) =
          (((i : ℕ) + 1 : ℕ) : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, zpow_sub₀ hvh, zpow_natCast, zpow_natCast, hn,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hvh)])
    omega
  refine ⟨t, hunif, fun h hh => ?_⟩
  have hvt0 : V.1.valuation t ≠ 0 := by
    rw [ht]; exact (lt_of_lt_of_le (lt_of_le_of_ne zero_le (Ne.symm hva0)) hγS.1).ne'
  have ht0 : t ≠ 0 := fun h0 => hvt0 (by rw [h0, map_zero])
  obtain ⟨j1, hj1, n1, h1⟩ := hpig h hh
  obtain ⟨j2, hj2, n2, h2⟩ := hpig t ht0
  obtain ⟨gu, hgu⟩ := isUnit_iff_ne_zero.mpr ((Valuation.ne_zero_iff V.1.valuation).mpr hh)
  obtain ⟨tu, htu⟩ := isUnit_iff_ne_zero.mpr hvt0
  obtain ⟨au, hau⟩ := isUnit_iff_ne_zero.mpr hva0
  rw [← hgu, ← hau, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj] at h1
  rw [← htu, ← hau, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj] at h2
  have hτ : tu < 1 := by rw [← Units.val_lt_val, htu, Units.val_one]; exact hunif.1
  have hmax : ∀ x : (V.1.ValueGroup)ˣ, x < 1 → x ≤ tu := by
    intro x hx
    obtain ⟨b, hb'⟩ := V.1.valuation_surjective (x : V.1.ValueGroup)
    have hb1 : V.1.valuation b < 1 := by rw [hb', ← Units.val_one, Units.val_lt_val]; exact hx
    rw [← Units.val_le_val, htu, ← hb']; exact hunif.2 b hb1
  obtain ⟨J, hJ, M, hM⟩ := comb au tu gu hτ j1 n1 hj1 h1 j2 n2 hj2 h2
  obtain ⟨s, hs⟩ := key tu gu hτ hmax J hJ M hM
  exact ⟨s, by rw [← hgu, ← htu, hs, Units.val_zpow_eq_zpow_val]⟩

end Z
end PadicSections
