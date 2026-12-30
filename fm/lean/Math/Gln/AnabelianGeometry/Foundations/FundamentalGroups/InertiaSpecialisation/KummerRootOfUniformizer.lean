import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.CanonicalGeneratorReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.RootsOfUnityConstant
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.TowerResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorKummerRoot

open B

variable {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} {S : Set (HPlace k (RatFunc k))}

local notation "E" => twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S

theorem const_val (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (c : k) (hc : c ≠ 0) :
    W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) = 1 := by
  have h1 := (W.1.valuation_le_one_iff _).2 (W.2.2 c)
  have h2 := (W.1.valuation_le_one_iff _).2 (W.2.2 c⁻¹)
  have hm : W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) *
      W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have : W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) *
      W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c⁻¹)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [hm] at this
  exact lt_irrefl _ this

theorem stab_res (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)
    (si : towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (hsi : si ∈ twStab W) (e : E)
    (he : e ∈ W.1) : W.1.valuation (si e - e) < 1 := by
  obtain ⟨c, hc⟩ := tower_place_residueField_eq_const (ratFunc_isFunField k) W he
  set C := algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)
  have hC : si C = C := si.commutes _
  have h1 := valuation_map_lt_one_of_stabilizes W.1 si hsi hc
  rw [map_sub, hC] at h1
  have h2 : si e - e = (si e - C) - (e - C) := by ring
  rw [h2]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

theorem unit_val (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (z : E) (hz : z ≠ 0)
    (h1 : z ∈ W.1) (h2 : z⁻¹ ∈ W.1) : W.1.valuation z = 1 := by
  have a1 := (W.1.valuation_le_one_iff _).2 h1
  have a2 := (W.1.valuation_le_one_iff _).2 h2
  have hm : W.1.valuation z * W.1.valuation z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  refine le_antisymm a1 ?_
  calc (1 : _) = W.1.valuation z * W.1.valuation z⁻¹ := hm.symm
    _ ≤ W.1.valuation z := mul_le_of_le_one_right' a2

theorem unif_div (V : HPlace k (RatFunc k)) (s t : RatFunc k) (hs : IsUnif V s) (ht : IsUnif V t) :
    t / s ∈ V.1 ∧ (t / s)⁻¹ ∈ V.1 := by
  have hs0 := ne_zero_of_isUnif₉ V s hs
  have ht0 := ne_zero_of_isUnif₉ V t ht
  have e : V.1.valuation s = V.1.valuation t := le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)
  have hvs : V.1.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  constructor
  · rw [← V.1.valuation_le_one_iff, map_div₀, e, div_self ((Valuation.ne_zero_iff _).2 ht0)]
  · rw [← V.1.valuation_le_one_iff, map_inv₀, map_div₀, e, div_self ((Valuation.ne_zero_iff _).2 ht0),
      inv_one]

theorem val_pow_one (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (z : E) (N : ℕ)
    (hN : N ≠ 0) (h : W.1.valuation z ^ N = 1) : W.1.valuation z = 1 := by
  rcases lt_trichotomy (W.1.valuation z) 1 with hlt | heq | hgt
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le hlt hN))
  · exact heq
  · exact absurd h (ne_of_gt (one_lt_pow₀ hgt hN))

end CanonicalGeneratorKummerRoot

open CanonicalGeneratorKummerRoot in
theorem canonicalGeneratorKummerCriterion_holds : CanonicalGeneratorKummerCriterion := by
  intro k _ _ l S W V hWV s hs b y0 hy0 ze si hze
  have hs0 : s ≠ 0 := ne_zero_of_isUnif₉ V s hs
  have hιs : algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) s ≠ 0 :=
    (map_ne_zero _).2 hs0
  have hN0 : l ^ b ≠ 0 := by
    intro h
    rw [h, pow_zero] at hy0
    have h1 : s = 1 := (algebraMap (RatFunc k) _).injective (by rw [← hy0, map_one])
    have := hs.1
    rw [h1, map_one] at this
    exact lt_irrefl _ this
  have hyp525 : y0 ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hy0
    exact hιs hy0.symm
  have hze0 : ze ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hze
    exact zero_ne_one hze
  have hmemV : ∀ x ∈ V.1, algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) x ∈ W.1 := by
    intro x hx
    rw [← hWV] at hx
    exact hx
  constructor
  · rintro ⟨hst, hcan⟩
    refine ⟨hst, ?_⟩
    have h1 := hcan V hWV s hs 1 y0 hyp525 (by
      rw [hy0, zpow_neg, zpow_one, mul_inv_cancel₀ hιs, map_one])
    have hω : (si y0 / y0) ^ (l ^ b) = 1 := by
      rw [div_pow, ← map_pow, hy0, AlgEquiv.commutes, div_self hιs]
    obtain ⟨c, hc⟩ := towerRootOfUnityIsConstant_holds k l S (si y0 / y0) (l ^ b) (Nat.one_le_iff_ne_zero.2 hN0) hω
    rw [zpow_one, hc, ← map_sub, ← map_sub] at h1
    have hce : c - ze = 0 := by
      by_contra hne
      rw [const_val W _ hne] at h1
      exact lt_irrefl _ h1
    have : si y0 = si y0 / y0 * y0 := by rw [div_mul_cancel₀ _ hyp525]
    rw [this, hc, sub_eq_zero.1 hce]
  · rintro ⟨hst, hsy⟩
    refine ⟨hst, ?_⟩
    intro V' hV' t ht m y hy hv
    have hVV : V' = V := Subtype.ext (hV'.symm.trans hWV)
    subst hVV

    set ι := algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) with hι
    have ht0 : t ≠ 0 := ne_zero_of_isUnif₉ V' t ht
    have hιt : ι t ≠ 0 := (map_ne_zero _).2 ht0
    have hy0m : y0 ^ m ≠ 0 := zpow_ne_zero _ hyp525
    set e := y / y0 ^ m with he
    have he0 : e ≠ 0 := div_ne_zero hy hy0m
    have hts := unif_div V' s t hs ht
    have hq : W.1.valuation (ι (t / s)) = 1 := by
      refine unit_val W _ ((map_ne_zero _).2 (div_ne_zero ht0 hs0)) (hmemV _ hts.1) ?_
      rw [← map_inv₀]
      exact hmemV _ hts.2
    have heN : e ^ (l ^ b) = (y ^ (l ^ b) * ι t ^ (-m)) * ι (t / s) ^ m := by
      have h1 : (y0 ^ m) ^ (l ^ b) = ι s ^ m := by
        rw [← hy0, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [he, div_pow, h1, map_div₀, div_zpow, zpow_neg]
      field_simp
    have hev : W.1.valuation e = 1 := by
      refine val_pow_one W e _ hN0 ?_
      rw [← map_pow, heN, map_mul, hv, map_zpow₀, hq, one_zpow, one_mul]
    have heW : e ∈ W.1 := (W.1.valuation_le_one_iff _).1 hev.le
    have hyE : y = e * y0 ^ m := by rw [he, div_mul_cancel₀ _ hy0m]
    set Cz := ι (algebraMap k (RatFunc k) ze) with hCz
    have hCz0 : Cz ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hze0)
    have hsiy : si y = si e * Cz ^ m * y0 ^ m := by
      rw [hyE, map_mul, map_zpow₀, hsy, mul_zpow, mul_assoc]
    have hkey : si y / y - Cz ^ m = Cz ^ m * ((si e - e) / e) := by
      rw [hsiy, hyE]
      field_simp
    rw [hkey, map_mul, map_zpow₀, const_val W ze hze0, one_zpow, one_mul, map_div₀, hev, div_one]
    exact stab_res W si hst e heW

end G
end PadicSections
