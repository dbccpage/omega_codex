import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorDescent

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorUniqueness

open B FrattiniFrame TowerRestriction TowerInclusionValuation

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S₀ S₁ : Set (HPlace k L)}

theorem isCanonicalGeneratorAtLevel_of_canonical {S : Set (HPlace k L)} {z : ℕ → k} {W : towerPlace k L A l S}
    {si : towerGaloisGroup₂ k L A l S} (hc : twCan z W si) (a : ℕ) : IsCanonicalGeneratorAtLevel l a (z a) W si := by
  unfold IsCanonicalGeneratorAtLevel
  exact ⟨hc.1, fun V hV t ht m y hy hv => hc.2 V hV t ht a m y hy hv⟩

theorem can_down (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) {z : ℕ → k}
    (si : towerGaloisGroup₂ k L A l S₁) (ta : towerGaloisGroup₂ k L A l S₀) (hst : ∀ y, inc h (ta y) = si (inc h y))
    (hc : twCan z W₁ si) : twCan z W₀ ta := by
  have hd := fun a => down h W₁ W₀ hA si ta hst (isCanonicalGeneratorAtLevel_of_canonical hc a)
  unfold IsCanonicalGeneratorAtLevel at hd
  unfold twCan
  exact ⟨(hd 0).1, fun V hV t ht a m y hy hv => (hd a).2 V hV t ht m y hy hv⟩

theorem zpow_pow_mul_pow_zpow_neg {G : Type} [CommGroupWithZero G] {x : G} (hx : x ≠ 0) (j m : ℤ) (n N : ℕ) :
    (x ^ j) ^ n * (x ^ N) ^ (-m) = x ^ (j * n - N * m) := by
  rw [← zpow_natCast (x ^ j), ← zpow_mul, ← zpow_natCast x N, ← zpow_mul, sub_eq_add_neg,
    zpow_add₀ hx, mul_neg]

theorem canonical_generator_eq_of_no_root (hb : twBase k L A l) (W₀ : towerPlace k L A l S₀) {z : ℕ → k} (_hz : twRoots k l z)
    {b : ℕ} {ze : k} (hzb : z b = ze) {c₀ : towerGaloisGroup₂ k L A l S₀} (hcan0 : twCan z W₀ c₀)
    (huniq : ∃! si, twCan z W₀ si) {V : HPlace k L} (hV0 : W₀.1.comap (algebraMap L _) = V.1)
    {t : L} (ht : IsUnif V t) {ta : towerGaloisGroup₂ k L A l S₀} (hta : IsCanonicalGeneratorAtLevel l b ze W₀ ta)
    (hρ : ¬ ∃ ρ : twT k L A l S₀, ρ ≠ 0 ∧
      W₀.1.valuation ρ ^ (l ^ b) = W₀.1.valuation (algebraMap L _ t)) : ta = c₀ := by
  apply huniq.unique _ hcan0
  unfold IsCanonicalGeneratorAtLevel at hta
  obtain ⟨hta1, hta2⟩ := hta
  unfold twCan
  refine ⟨hta1, fun V' hV' t' ht' a m y hy hv => ?_⟩
  obtain ⟨π, e, hπ0, hj, hte, -⟩ := UniformizerRootLayer.layer hb W₀ V hV0 ht y
  obtain ⟨j, hyj⟩ := hj hy
  have hvπ : W₀.1.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have heb : e ≤ b := by
    by_contra hlt
    rw [not_le] at hlt
    apply hρ
    refine ⟨π ^ (l ^ (e - b)), pow_ne_zero _ hπ0, ?_⟩
    rw [map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, hte]
  have hv1 : W₀.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-(j * (l : ℤ) ^ (b - e)))) = 1 := by
    rw [map_mul, map_pow, map_zpow₀, hyj, hte, zpow_pow_mul_pow_zpow_neg hvπ]
    have hpow : (l : ℤ) ^ e * (l : ℤ) ^ (b - e) = (l : ℤ) ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' heb]
    have h0 : j * ((l ^ b : ℕ) : ℤ) - ((l ^ e : ℕ) : ℤ) * (j * (l : ℤ) ^ (b - e)) = 0 := by
      push_cast
      rw [← hpow]
      ring
    rw [h0, zpow_zero]
  have hmz : ∀ (c : k) (n : ℤ), algebraMap L (twT k L A l S₀) (algebraMap k L c) ^ n =
      algebraMap L (twT k L A l S₀) (algebraMap k L (c ^ n)) := by
    intro c n
    rw [map_zpow₀, map_zpow₀]
  have h1 := hta2 V hV0 t ht _ y hy hv1
  have h2 := hcan0.2 V hV0 t ht b _ y hy hv1
  have h3 := hcan0.2 V' hV' t' ht' a m y hy hv
  have h4 := valuation_sub_lt_one_trans₃ W₀.1 (valuation_sub_lt_one_symm₃ W₀.1 h2) h3
  rw [hmz, hmz] at h4
  have h5 := const_eq_of_valuation_sub_lt_one₇ W₀.1 (fun c => W₀.2.2 c) h4
  rw [hmz, ← h5, hzb, ← hmz]
  exact h1

end CanonicalGeneratorUniqueness
end G
end PadicSections
