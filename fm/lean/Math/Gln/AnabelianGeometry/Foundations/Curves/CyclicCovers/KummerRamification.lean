import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Main

namespace PadicSections
namespace G
open B

theorem exists_eq_sum_range_algebraMap_mul_pow {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 1 ≤ n)
    {f : F} {y : E} (hy : y ^ n = algebraMap F E f)
    (hg : IntermediateField.adjoin F ({y} : Set E) = ⊤) (x : E) :
    ∃ g : ℕ → F, x = ∑ i ∈ Finset.range n, algebraMap F E (g i) * y ^ i := by
  classical
  have hn0 : n ≠ 0 := by omega
  set q : Polynomial F := Polynomial.X ^ n - Polynomial.C f with hq
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C f hn0
  have hqd : q.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hq1 : q ≠ 1 := by intro h; rw [h, Polynomial.natDegree_one] at hqd; omega
  have hqy : Polynomial.aeval y q = 0 := by simp [hq, hy]
  have hint : IsIntegral F y := ⟨q, hqm, by rw [← Polynomial.aeval_def]; exact hqy⟩
  have hx : x ∈ Algebra.adjoin F ({y} : Set E) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hg]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  rw [← hp]
  refine ⟨fun i => (p %ₘ q).coeff i, ?_⟩
  change Polynomial.aeval y p = _
  have hlt : (p %ₘ q).natDegree < n := hqd ▸ Polynomial.natDegree_modByMonic_lt p hqm hq1
  conv_lhs => rw [← Polynomial.modByMonic_add_div p q]
  rw [map_add, map_mul, hqy, zero_mul, add_zero, Polynomial.aeval_eq_sum_range' hlt]
  simp [Algebra.smul_def]

theorem exists_valuation_sum_eq_max_of_pairwise_ne {R Γ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {n : ℕ} (hn : 1 ≤ n) (z : ℕ → R)
    (hd : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j → z i ≠ 0 → z j ≠ 0 →
      v (z i) ≠ v (z j)) :
    ∃ i0 ∈ Finset.range n, v (∑ i ∈ Finset.range n, z i) = v (z i0) ∧
      ∀ i ∈ Finset.range n, v (z i) ≤ v (z i0) := by
  classical
  obtain ⟨i0, hi0, hmax⟩ :=
    Finset.exists_max_image (Finset.range n) (fun i => v (z i)) ⟨0, by simp; omega⟩
  refine ⟨i0, hi0, ?_, hmax⟩
  by_cases h0 : v (z i0) = 0
  · have hz : ∀ i ∈ Finset.range n, z i = 0 := fun i hi => by
      have h1 : v (z i) ≤ v (z i0) := hmax i hi
      rw [h0] at h1
      exact (Valuation.zero_iff v).1 (le_antisymm h1 zero_le)
    rw [Finset.sum_eq_zero hz, h0, Valuation.map_zero]
  · have hz0 : z i0 ≠ 0 := fun h => h0 (by rw [h, Valuation.map_zero])
    rw [← Finset.add_sum_erase _ _ hi0, Valuation.map_add_eq_of_lt_left]
    refine v.map_sum_lt h0 (fun i hi => ?_)
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    have hi' : i ∈ Finset.range n := Finset.mem_of_mem_erase hi
    by_cases hzi : z i = 0
    · rw [hzi, Valuation.map_zero]; exact zero_lt_iff.2 h0
    · exact lt_of_le_of_ne (hmax i hi') (hd i hi' i0 hi0 hne hzi hz0)

theorem eq_of_zpow_eq_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m m' : ℤ} (h : a ^ m = a ^ m') : m = m' :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1).injective h

theorem pos_of_zpow_lt_one_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m : ℤ} (h : a ^ m < 1) : 0 < m := by
  have := (zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1).lt_iff_gt (a := m) (b := 0)
  rw [zpow_zero] at this
  exact this.1 h


theorem valuation_algebraMap_eq_valuation_algebraMap_zpow {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (V : HPlace k F) (W : HPlace k E) (hW : FunctionFieldPlaceLiesOver W V) {t : F}
    (ht : IsUnif V t) {g : F} {m : ℤ} (hg : V.1.valuation g = V.1.valuation t ^ m) :
    W.1.valuation (algebraMap F E g) = W.1.valuation (algebraMap F E t) ^ m := by
  have hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1 := fun a => by
    unfold FunctionFieldPlaceLiesOver at hW
    rw [← hW, ValuationSubring.mem_comap]
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  have htm : t ^ m ≠ 0 := zpow_ne_zero _ ht0
  set a := g * (t ^ m)⁻¹ with ha
  have hva : V.1.valuation a = 1 := by
    rw [ha, map_mul, map_inv₀, map_zpow₀, hg,
      mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 ht0))]
  have ha0 : a ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hva; exact zero_ne_one hva
  have h1 : W.1.valuation (algebraMap F E a) ≤ 1 :=
    (W.1.valuation_le_one_iff _).2 ((hmem a).2 ((V.1.valuation_le_one_iff _).1 hva.le))
  have h2 : W.1.valuation (algebraMap F E a⁻¹) ≤ 1 := by
    refine (W.1.valuation_le_one_iff _).2 ((hmem _).2 ((V.1.valuation_le_one_iff _).1 ?_))
    rw [map_inv₀, hva, inv_one]
  have h3 : W.1.valuation (algebraMap F E a) * W.1.valuation (algebraMap F E a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have h4 : W.1.valuation (algebraMap F E a) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ _ := mul_le_of_le_one_right' h2
  have hg' : g = a * t ^ m := by rw [ha, mul_assoc, inv_mul_cancel₀ htm, mul_one]
  rw [hg', map_mul, map_mul, h4, one_mul, map_zpow₀, map_zpow₀ (W.1.valuation)]

theorem valuation_algebraMap_uniformizer_lt_one {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (V : HPlace k F) (W : HPlace k E) (hW : FunctionFieldPlaceLiesOver W V) {t : F}
    (ht : IsUnif V t) : W.1.valuation (algebraMap F E t) < 1 := by
  have hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1 := fun a => by
    unfold FunctionFieldPlaceLiesOver at hW
    rw [← hW, ValuationSubring.mem_comap]
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  have hv : 1 < V.1.valuation t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))).2 ht.1
  have hn : t⁻¹ ∉ V.1 := fun h => absurd ((V.1.valuation_le_one_iff _).2 h) (not_le.2 hv)
  have hw : 1 < W.1.valuation (algebraMap F E t⁻¹) := by
    by_contra h
    exact hn ((hmem _).1 ((W.1.valuation_le_one_iff _).1 (not_lt.1 h)))
  rw [map_inv₀, map_inv₀] at hw
  have := inv_lt_one_of_one_lt₀ hw
  rwa [inv_inv] at this

theorem mul_add_mul_ne_of_isCoprime {n : ℕ} {d : ℤ} (hcop : IsCoprime d (n : ℤ)) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) (a b : ℤ) : (n : ℤ) * a + d * i ≠ n * b + d * j := by
  intro h
  have h1 : (n : ℤ) ∣ d * ((i : ℤ) - j) := ⟨b - a, by linear_combination h⟩
  have h2 : (n : ℤ) ∣ ((i : ℤ) - j) := hcop.symm.dvd_of_dvd_mul_left h1
  have h3 : |(i : ℤ) - j| < n := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h2 h3
  omega

theorem valuation_algebraMap_mul_pow_eq_zpow {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (hF : IsFunField k F) (hE : IsFunField k E) {n : ℕ} (hn : 1 ≤ n)
    {f : F} {y : E} (hy : y ^ n = algebraMap F E f)
    (hgen : IntermediateField.adjoin F ({y} : Set E) = ⊤)
    (V : HPlace k F) (W : HPlace k E) (hW : FunctionFieldPlaceLiesOver W V) {t : F} (ht : IsUnif V t)
    {s : E} (hs : IsUnif W s) {d : ℤ} (hfd : V.1.valuation f = V.1.valuation t ^ d)
    (hcop : IsCoprime d (n : ℤ)) :
    W.1.valuation (algebraMap F E t) = W.1.valuation s ^ (n : ℤ) ∧
      ∀ g : F, g ≠ 0 → ∀ m : ℤ, V.1.valuation g = V.1.valuation t ^ m → ∀ i : ℕ,
        W.1.valuation (algebraMap F E g * y ^ i) = W.1.valuation s ^ ((n : ℤ) * m + d * i) := by
  set ws := W.1.valuation s with hws
  have obj609 : ws ≠ 0 := Voc_unif_ne_zero W hs
  have obj610 : ws < 1 := hs.1
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hfd
    exact zpow_ne_zero d (Voc_unif_ne_zero V ht) hfd.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hf0 ((map_eq_zero_iff _ (algebraMap F E).injective).1 hy.symm)
  obtain ⟨e, he⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hE W hs
    ((map_ne_zero_iff _ (algebraMap F E).injective).2 ht0)
  obtain ⟨c, hc⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hE W hs hy0
  rw [← hws] at he hc
  have hepos : 0 < e := pos_of_zpow_lt_one_of_lt_one obj609 obj610 (he ▸ valuation_algebraMap_uniformizer_lt_one V W hW ht)
  have hwf := valuation_algebraMap_eq_valuation_algebraMap_zpow V W hW ht hfd
  have hcn : c * n = e * d := by
    apply eq_of_zpow_eq_of_lt_one obj609 obj610
    rw [zpow_mul, ← hc, zpow_mul, ← he, ← hwf, ← hy, map_pow, zpow_natCast]
  obtain ⟨e', he'⟩ : (n : ℤ) ∣ e := hcop.symm.dvd_of_dvd_mul_right ⟨c, by rw [← hcn]; ring⟩
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hcd : c = d * e' := by
    apply mul_right_cancel₀ hn0
    rw [hcn, he']; ring
  have he'pos : 0 < e' := by
    rw [he'] at hepos; exact pos_of_mul_pos_right hepos (by omega)
  have hterm : ∀ g : F, g ≠ 0 → ∀ m : ℤ, V.1.valuation g = V.1.valuation t ^ m → ∀ i : ℕ,
      W.1.valuation (algebraMap F E g * y ^ i) = ws ^ (e' * ((n : ℤ) * m + d * i)) := by
    intro g hg m hm i
    rw [map_mul, valuation_algebraMap_eq_valuation_algebraMap_zpow V W hW ht hm, he, map_pow, hc, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ obj609, he', hcd]
    congr 1; ring
  have he1 : e' = 1 := by
    obtain ⟨g, hg⟩ := exists_eq_sum_range_algebraMap_mul_pow hn hy hgen s
    have hdist : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
        algebraMap F E (g i) * y ^ i ≠ 0 → algebraMap F E (g j) * y ^ j ≠ 0 →
        W.1.valuation (algebraMap F E (g i) * y ^ i) ≠
          W.1.valuation (algebraMap F E (g j) * y ^ j) := by
      intro i hi j hj hij hzi hzj hval
      have hgi : g i ≠ 0 := fun h => hzi (by rw [h, map_zero, zero_mul])
      have hgj : g j ≠ 0 := fun h => hzj (by rw [h, map_zero, zero_mul])
      obtain ⟨mi, hmi⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgi
      obtain ⟨mj, hmj⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgj
      rw [hterm _ hgi _ hmi, hterm _ hgj _ hmj] at hval
      have := eq_of_zpow_eq_of_lt_one obj609 obj610 hval
      exact mul_add_mul_ne_of_isCoprime hcop (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij mi mj
        (mul_left_cancel₀ he'pos.ne' this)
    obtain ⟨i0, hi0, hmax, -⟩ := exists_valuation_sum_eq_max_of_pairwise_ne W.1.valuation hn _ hdist
    rw [← hg, ← hws] at hmax
    have hz0 : algebraMap F E (g i0) * y ^ i0 ≠ 0 := by
      intro h; rw [h, Valuation.map_zero] at hmax; exact obj609 hmax
    have hgi : g i0 ≠ 0 := fun h => hz0 (by rw [h, map_zero, zero_mul])
    obtain ⟨mi, hmi⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgi
    rw [hterm _ hgi _ hmi] at hmax
    have h1 := eq_of_zpow_eq_of_lt_one obj609 obj610 (hmax.symm.trans (zpow_one ws).symm)
    exact Int.eq_one_of_mul_eq_one_right he'pos.le h1
  subst he1
  exact ⟨by rw [he, he', mul_one], fun g hg m hm i => by rw [hterm g hg m hm i, one_mul]⟩

theorem sum_algebraMap_mul_pow_mem_iff {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (hF : IsFunField k F) {n : ℕ} (hn : 1 ≤ n) {y : E}
    (V : HPlace k F) (W : HPlace k E) {t : F} (ht : IsUnif V t) {s : E} (hs : IsUnif W s)
    {d : ℤ} (hcop : IsCoprime d (n : ℤ))
    (hterm : ∀ g : F, g ≠ 0 → ∀ m : ℤ, V.1.valuation g = V.1.valuation t ^ m → ∀ i : ℕ,
        W.1.valuation (algebraMap F E g * y ^ i) = W.1.valuation s ^ ((n : ℤ) * m + d * i))
    (g : ℕ → F) :
    (∑ i ∈ Finset.range n, algebraMap F E (g i) * y ^ i) ∈ W.1 ↔
      ∀ i ∈ Finset.range n, g i ≠ 0 → ∀ m : ℤ, V.1.valuation (g i) = V.1.valuation t ^ m →
        0 ≤ (n : ℤ) * m + d * i := by
  have obj609 : W.1.valuation s ≠ 0 := Voc_unif_ne_zero W hs
  have obj610 : W.1.valuation s < 1 := hs.1
  have hle : ∀ a : ℤ, W.1.valuation s ^ a ≤ 1 ↔ 0 ≤ a := fun a => by
    rw [← zpow_zero (W.1.valuation s)]
    exact (zpow_right_strictAnti₀ (zero_lt_iff.2 obj609) obj610).le_iff_ge
  have hdist : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
      algebraMap F E (g i) * y ^ i ≠ 0 → algebraMap F E (g j) * y ^ j ≠ 0 →
      W.1.valuation (algebraMap F E (g i) * y ^ i) ≠
        W.1.valuation (algebraMap F E (g j) * y ^ j) := by
    intro i hi j hj hij hzi hzj hval
    have hgi : g i ≠ 0 := fun h => hzi (by rw [h, map_zero, zero_mul])
    have hgj : g j ≠ 0 := fun h => hzj (by rw [h, map_zero, zero_mul])
    obtain ⟨mi, hmi⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgi
    obtain ⟨mj, hmj⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgj
    rw [hterm _ hgi _ hmi, hterm _ hgj _ hmj] at hval
    exact mul_add_mul_ne_of_isCoprime hcop (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij mi mj
      (eq_of_zpow_eq_of_lt_one obj609 obj610 hval)
  obtain ⟨i0, hi0, hmax, hall⟩ := exists_valuation_sum_eq_max_of_pairwise_ne W.1.valuation hn _ hdist
  rw [← W.1.valuation_le_one_iff, hmax]
  constructor
  · intro h i hi hgi m hm
    rw [← hle, ← hterm _ hgi _ hm]
    exact (hall i hi).trans h
  · intro h
    by_cases hgi : g i0 = 0
    · rw [hgi, map_zero, zero_mul, Valuation.map_zero]; exact zero_le
    · obtain ⟨m, hm⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF V ht hgi
      rw [hterm _ hgi _ hm, hle]
      exact h i0 hi0 hgi m hm

theorem exists_valuationSubring_algebraMap_mem_iff {F K : Type} [Field F] [Field K] [Algebra F K] (V : ValuationSubring F) :
    ∃ W : ValuationSubring K, ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ V := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap F K).comp V.subtype)
  refine ⟨A, fun a => ⟨fun ha => ?_, fun ha => h ⟨a, ha⟩⟩⟩
  by_contra hav
  have ha0 : a ≠ 0 := by rintro rfl; exact hav V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left hav
  have hu : IsUnit (((algebraMap F K).comp V.subtype).codRestrict A.toSubring h ⟨a⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F K a, ha⟩, Subtype.ext (by simp [ha0])⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hl.map_nonunit _ hu)
  have hb' : (b : F) = a := by
    have := congrArg Subtype.val hb
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    field_simp at this
    exact this
  exact hav (hb' ▸ b.2)

theorem kummerTotallyRamifiedExists_of (_hkd : KummerCoverDegree) : KummerTotallyRamifiedExists := by
  intro k F _ _ _ _ hF n f D V _ hn hD hcop C
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  obtain ⟨W0, hW0⟩ := exists_valuationSubring_algebraMap_mem_iff (K := C.E) V.1
  have hk : ∀ c : k, algebraMap k C.E c ∈ W0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k F C.E, hW0]; exact V.2.1 c
  have hne : W0 ≠ ⊤ := by
    intro h
    have hi : t⁻¹ ∈ V.1 := (hW0 _).1 (by rw [h]; exact ValuationSubring.mem_top _)
    have h1 := (V.1.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h1
    have h2 := (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))).2 ht.1
    exact absurd h1 (not_le.2 h2)
  let W : HPlace k C.E := ⟨W0, hk, hne⟩
  have hW : FunctionFieldPlaceLiesOver W V := by
    unfold FunctionFieldPlaceLiesOver; ext a; rw [ValuationSubring.mem_comap]; exact hW0 a
  have key := fun (W' : HPlace k C.E) (hW' : FunctionFieldPlaceLiesOver W' V) (s : C.E) (hs : IsUnif W' s) (t' : F)
    (ht' : IsUnif V t') => valuation_algebraMap_mul_pow_eq_zpow hF C.ff hn C.pow C.gen V W' hW' ht' hs (hD V t' ht') hcop
  refine ⟨W, hW, fun W' hW' => ?_, fun t' s ht' hs => ?_⟩
  · obtain ⟨s, hs⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ C.ff W
    obtain ⟨s', hs'⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ C.ff W'
    apply Subtype.ext
    ext x
    obtain ⟨g, hg⟩ := exists_eq_sum_range_algebraMap_mul_pow hn C.pow C.gen x
    rw [hg, sum_algebraMap_mul_pow_mem_iff hF hn V W' ht hs' hcop (key W' hW' s' hs' t ht).2 g,
      sum_algebraMap_mul_pow_mem_iff hF hn V W ht hs hcop (key W hW s hs t ht).2 g]
  · rw [(key W hW s hs t' ht').1, zpow_natCast]

theorem kummerTotallyRamified_of (hkd : KummerCoverDegree) : KummerTotallyRamified := by
  intro k F _ _ _ _ hF n f D V h1 hn hD hcop C
  obtain ⟨W, hW, hu, hi⟩ := kummerTotallyRamifiedExists_of hkd k F hF n f D V h1 hn hD hcop C
  exact ⟨W, ⟨hW, hi⟩, fun W' hW' => hu W' hW'.1⟩

end G
end PadicSections
