import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

omit [IsAlgClosed k'] in
theorem tM_sub_cM_eq_algebraMap_X_sub {l n : ℕ} (a : Fin n → Option k') (c : k') :
    tM l a - cM l a c =
      algebraMap (RatFunc k') (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c) := by
  rw [map_sub]; rfl

theorem kummerCharacter_inertiaGenerator_finite {l n : ℕ} [Fact l.Prime] (a : Fin n → Option k') (ha : PtNorm a)
    (z : ℕ → k') (hz : twRoots k' l z) (i : Fin n) (ci : k') (hci : a i = some ci)
    (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hr00 : r 0 = tM l a - cM l a ci) (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m)
    (j : Fin n) (cj : k') (hcj : a j = some cj)
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a))
    (hW : twOverSet k' (RatFunc k') {V | OverPt (a j) V} _ W.1) (si : MarkedLineGaloisGroup l a)
    (hsi : twCan z W si) :
    Multiplicative.toAdd (ch si) = if i = j then 1 else 0 := by
  obtain ⟨V₀, hV₀, hc⟩ := hW
  have hV : OverPt (some cj) V₀ := by rw [← hcj]; exact hV₀
  rw [tM_sub_cM_eq_algebraMap_X_sub] at hr00
  by_cases hij : i = j
  · subst hij
    rw [hci] at hcj
    cases hcj
    rw [if_pos rfl, ← Int.cast_one]
    refine kummerCharacter_inertiaGenerator_of_valuation a z hz r hr0 hrs ch hrel W si hsi V₀ hc _ (isUnif_X_sub_C_of_overPt V₀ ci hV) 1 ?_
    have ht0 : algebraMap (RatFunc k') (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') ci) ≠ 0 := by
      rw [← hr00]; exact hr0 0
    rw [hr00, zpow_neg_one, mul_inv_cancel₀ ht0, map_one]
  · rw [if_neg hij, ← Int.cast_zero]
    have hne : ci ≠ cj := fun h => hij (ha.1 (by rw [hci, hcj, h]))
    refine kummerCharacter_inertiaGenerator_of_valuation a z hz r hr0 hrs ch hrel W si hsi V₀ hc _ (isUnif_X_sub_C_of_overPt V₀ cj hV) 0 ?_
    rw [neg_zero, zpow_zero, mul_one, hr00]
    exact valuation_algebraMap_eq_one_of_comap_eq₂ W.1 V₀.1 hc _ (valuation_X_sub_C_eq_one_of_ne V₀ cj ci hV hne)

omit [IsAlgClosed k'] in
theorem kummerCharacter_inertiaGenerator_infty {l n : ℕ} [Fact l.Prime] (a : Fin n → Option k')
    (z : ℕ → k') (hz : twRoots k' l z) (ci : k')
    (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hr00 : r 0 = tM l a - cM l a ci) (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m)
    (j : Fin n) (hcj : a j = none)
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a))
    (hW : twOverSet k' (RatFunc k') {V | OverPt (a j) V} _ W.1) (si : MarkedLineGaloisGroup l a)
    (hsi : twCan z W si) :
    Multiplicative.toAdd (ch si) = -1 := by
  obtain ⟨V₀, hV₀, hc⟩ := hW
  have hV : OverPt none V₀ := by rw [← hcj]; exact hV₀
  rw [tM_sub_cM_eq_algebraMap_X_sub] at hr00
  rw [show (-1 : ℤ_[l]) = ((-1 : ℤ) : ℤ_[l]) by simp]
  refine kummerCharacter_inertiaGenerator_of_valuation a z hz r hr0 hrs ch hrel W si hsi V₀ hc _ (isUnif_inv_X_of_overPt_infty V₀ hV) (-1) ?_
  rw [neg_neg, zpow_one, hr00, ← map_mul]
  exact valuation_algebraMap_eq_one_of_comap_eq₂ W.1 V₀.1 hc _ (inf_other V₀ hV ci)

end HR
end G
end PadicSections
