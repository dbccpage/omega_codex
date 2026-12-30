import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.ValuationApproximation
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Main

namespace PadicSections
namespace G
open B

theorem valuation_algebraMap_le_pow_of_le_pow {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (hF : IsFunField k F) (V : HPlace k F) (W : HPlace k E)
    (hW : FunctionFieldPlaceLiesOver W V) {t : F} (ht : IsUnif V t) {g : F} {N : ℕ}
    (hg : V.1.valuation g ≤ V.1.valuation t ^ N) :
    W.1.valuation (algebraMap F E g) ≤ W.1.valuation (algebraMap F E t) ^ N := by
  by_cases hg0 : g = 0
  · rw [hg0, map_zero, Valuation.map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hg0
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hmN : (N : ℤ) ≤ m := by
    rw [hm, ← zpow_natCast] at hg
    exact (zpow_right_strictAnti₀ (zero_lt_iff.2 ht0) ht.1).le_iff_ge.1 hg
  rw [valuation_algebraMap_eq_valuation_algebraMap_zpow V W hW ht hm, ← zpow_natCast]
  have hw0 : W.1.valuation (algebraMap F E t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap F E).injective]
    exact fun h => ht0 (by rw [h, Valuation.map_zero])
  exact (zpow_right_strictAnti₀ (zero_lt_iff.2 hw0) (valuation_algebraMap_uniformizer_lt_one V W hW ht)).le_iff_ge.2 hmN

theorem kummerUnramified_of (_hkd : KummerCoverDegree) : KummerUnramified := by
  intro k F _ _ _ _ hF n f D V hnk hn hD hdiv C W hW t ht
  obtain ⟨a, ha⟩ := hdiv
  have hft := hD V t ht
  rw [ha] at hft
  have htv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h => htv0 (by rw [h, Valuation.map_zero])
  have hmem : ∀ x : F, algebraMap F C.E x ∈ W.1 ↔ x ∈ V.1 := fun x => by
    unfold FunctionFieldPlaceLiesOver at hW
    rw [← hW, ValuationSubring.mem_comap]
  set u : F := f * t ^ (-((n : ℤ) * a)) with hu
  have hu1 : V.1.valuation u = 1 := by
    rw [hu, map_mul, map_zpow₀, hft, ← zpow_add₀ htv0, add_neg_cancel, zpow_zero]
  set y' : C.E := C.y * (algebraMap F C.E t) ^ (-a) with hy'd
  have hy' : y' ^ n = algebraMap F C.E u := by
    rw [hy'd, mul_pow, C.pow, ← zpow_natCast ((algebraMap F C.E t) ^ (-a)) n, ← zpow_mul, hu, map_mul,
      map_zpow₀]
    congr 2; ring
  have hgen' : IntermediateField.adjoin F ({y'} : Set C.E) = ⊤ := by
    rw [eq_top_iff, ← C.gen, IntermediateField.adjoin_simple_le_iff]
    have : C.y = y' * (algebraMap F C.E t) ^ a := by
      rw [hy'd, mul_assoc, ← zpow_add₀ ((map_ne_zero_iff _ (algebraMap F C.E).injective).2 ht0),
        neg_add_cancel, zpow_zero, mul_one]
    rw [this]
    exact mul_mem (IntermediateField.mem_adjoin_simple_self F y')
      (zpow_mem (IntermediateField.algebraMap_mem _ t) a)
  have hnF : V.1.valuation (n : F) = 1 := by
    have : (n : F) = algebraMap k F (n : k) := by simp
    rw [this]; exact degreeOnePlace_const V.1 V.2.1 hnk
  have hnE : W.1.valuation (n : C.E) = 1 := by
    have : (n : C.E) = algebraMap k C.E (n : k) := by simp
    rw [this]; exact degreeOnePlace_const W.1 W.2.1 hnk
  have hlt : ∀ x : F, V.1.valuation x < 1 → W.1.valuation (algebraMap F C.E x) < 1 :=
    fun x hx => lt_of_le_of_lt
      (by simpa using valuation_algebraMap_le_pow_of_le_pow hF V W hW ht (N := 1) (by simpa using ht.2 _ hx))
      (valuation_algebraMap_uniformizer_lt_one V W hW ht)
  obtain ⟨c, hc⟩ := degreeOnePlace_res V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) u ((V.1.valuation_le_one_iff u).1 hu1.le)
  have hcW : W.1.valuation (y' ^ n - algebraMap k C.E c) < 1 := by
    rw [hy', IsScalarTower.algebraMap_apply k F C.E c, ← map_sub]
    exact hlt _ hc
  obtain ⟨d, hdn, hyd⟩ := degreeOnePlace_root W.1 (by omega : n ≠ 0) c y' hcW
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu1] at hc; exact lt_irrefl _ hc
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hdn; exact hc0 hdn.symm
  have hdF : V.1.valuation (algebraMap k F d) = 1 := degreeOnePlace_const V.1 V.2.1 hd0
  have hdE : W.1.valuation (algebraMap k C.E d) = 1 := degreeOnePlace_const W.1 W.2.1 hd0
  have hbase : V.1.valuation ((algebraMap k F d) ^ n - u) ≤ V.1.valuation t := by
    rw [← map_pow, hdn]; apply ht.2; rw [← Valuation.map_neg, neg_sub]; exact hc
  have hit := exists_valuation_pow_sub_le_pow V.1 hnF hdF ht.1 hbase
  obtain ⟨s, hs⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ C.ff W
  set ws := W.1.valuation s with hws
  have obj609 : ws ≠ 0 := Voc_unif_ne_zero W hs
  have obj610 : ws < 1 := hs.1
  have hs0 : s ≠ 0 := fun h => obj609 (by rw [hws, h, Valuation.map_zero])
  have hat0 : algebraMap F C.E t ≠ 0 := (map_ne_zero_iff _ (algebraMap F C.E).injective).2 ht0
  obtain ⟨e, he⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ C.ff W hs hat0
  rw [← hws] at he
  have hepos : 0 < e := pos_of_zpow_lt_one_of_lt_one obj609 obj610 (he ▸ valuation_algebraMap_uniformizer_lt_one V W hW ht)
  obtain ⟨g, hg⟩ := exists_eq_sum_range_algebraMap_mul_pow hn hy' hgen' s
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun i => W.1.valuation (algebraMap F C.E (g i))) ⟨0, by simp; omega⟩
  have hgi0 : g i0 ≠ 0 := by
    intro h0
    apply hs0
    rw [hg]; refine Finset.sum_eq_zero (fun i hi => ?_)
    have h1 := hmax i hi
    rw [h0, map_zero, Valuation.map_zero] at h1
    rw [(Valuation.zero_iff _).1 (le_antisymm h1 zero_le), zero_mul]
  obtain ⟨m, hm⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ C.ff W hs
    ((map_ne_zero_iff _ (algebraMap F C.E).injective).2 hgi0)
  rw [← hws] at hm
  obtain ⟨γ, hγd, hγu⟩ := hit (m.natAbs + 2) (by omega)
  have hγdW : W.1.valuation (algebraMap F C.E γ - algebraMap k C.E d) < 1 := by
    rw [IsScalarTower.algebraMap_apply k F C.E d, ← map_sub]
    exact hlt _ hγd
  have hclose := valuation_sub_eq_valuation_pow_sub_pow W.1 hn hnE hdE hγdW hyd
  have hgy : W.1.valuation (y' - algebraMap F C.E γ) ≤
      ws ^ (e * ((m.natAbs + 2 : ℕ) : ℤ)) := by
    rw [← Valuation.map_neg, neg_sub, hclose, hy', ← map_pow, ← map_sub]
    refine (valuation_algebraMap_le_pow_of_le_pow hF V W hW ht hγu).trans ?_
    rw [he, ← zpow_natCast, ← zpow_mul]
  have hint : ∀ z : C.E, W.1.valuation (z - algebraMap k C.E d) < 1 → W.1.valuation z ≤ 1 :=
    fun z hz => by
      have : z = algebraMap k C.E d + (z - algebraMap k C.E d) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hdE]; exact hz), hdE]
  have hx := valuation_sum_mul_pow_eq_of_close W.1 (fun i => algebraMap F C.E (g i)) (hint _ hyd) (hint _ hγdW)
    hg hs0 (fun i hi => by
      have hN : (1 : ℤ) < m + e * ((m.natAbs + 2 : ℕ) : ℤ) := by
        push_cast
        have he1 : (1 : ℤ) ≤ e := hepos
        nlinarith [neg_le_abs m, abs_nonneg m,
          mul_nonneg (sub_nonneg.2 he1) (by positivity : (0 : ℤ) ≤ |m| + 2)]
      calc W.1.valuation (algebraMap F C.E (g i)) * W.1.valuation (y' - algebraMap F C.E γ)
          ≤ ws ^ m * ws ^ (e * ((m.natAbs + 2 : ℕ) : ℤ)) := mul_le_mul' (hm ▸ hmax i hi) hgy
        _ = ws ^ (m + e * ((m.natAbs + 2 : ℕ) : ℤ)) := (zpow_add₀ obj609 _ _).symm
        _ < ws ^ (1 : ℤ) := zpow_right_strictAnti₀ (zero_lt_iff.2 obj609) obj610 hN
        _ = ws := zpow_one ws)
  have hsum : ∑ i ∈ Finset.range n, algebraMap F C.E (g i) * algebraMap F C.E γ ^ i =
      algebraMap F C.E (∑ i ∈ Finset.range n, g i * γ ^ i) := by
    simp [map_sum, map_pow]
  rw [hsum] at hx
  set x := ∑ i ∈ Finset.range n, g i * γ ^ i with hxd
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero, Valuation.map_zero] at hx; exact obj609 hx.symm
  obtain ⟨m2, hm2⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hx0
  have htr := valuation_algebraMap_eq_valuation_algebraMap_zpow V W hW ht hm2
  rw [he, ← zpow_mul, hx] at htr
  have h1 : 1 = e * m2 := eq_of_zpow_eq_of_lt_one obj609 obj610 (by rw [zpow_one]; exact htr)
  have he1 : e = 1 := Int.eq_one_of_mul_eq_one_right hepos.le h1.symm
  refine ⟨valuation_algebraMap_uniformizer_lt_one V W hW ht, fun z hz => ?_⟩
  rw [he, he1, zpow_one]
  exact hs.2 z hz

end G
end PadicSections
