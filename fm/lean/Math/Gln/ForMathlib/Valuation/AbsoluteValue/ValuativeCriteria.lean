import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Ideal
import Gln.ForMathlib.Valuation.Ball
import Gln.ForMathlib.Valuation.AbsoluteValue.Real
import Gln.ForMathlib.Valuation.IntegralClosure.Domination
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Submodule
open scoped NNReal

section Discrete

variable {R E : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field E] [Algebra R E]
  [IsFractionRing R E]

open Order Pointwise nonZeroDivisors in
theorem ValuationSubring.IsOver.isPrincipalIdealRing [Ring.KrullDimLE 1 R] {W : ValuationSubring E}
    (hW : W.IsOver R) : IsPrincipalIdealRing W := by
  suffices WfDvdMonoid W from (IsBezout.tfae.out 4 2).1 this
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨x, chain⟩ ↦ ?_⟩
  let φ : R →+* W := (algebraMap R E).codRestrict W hW
  have ne (s : R⁰) : φ s ≠ 0 := by simp [φ, Subtype.ext_iff]
  have multiples (r) : ∃ s : R⁰, ∀ i ≤ r, ∃ u, φ u = φ s * x i := by
    simpa [φ, Subtype.ext_iff, Algebra.smul_def] using!
      IsLocalization.exist_integer_multiples R⁰ (.Iic r) (x · : ℕ → E)
  obtain ⟨t, a, a_eq⟩ := (multiples 1).imp fun _ h ↦ h 1 le_rfl
  have ha : a ∈ R⁰ := mem_nonZeroDivisors_of_ne_zero <|
    ne_zero_of_map (a_eq.trans_ne (mul_ne_zero (ne t) (chain 0).1))
  obtain ⟨r, r_eq⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top ha)
  obtain ⟨s, integral⟩ := multiples (r + 2)
  let J (y : W) : Ideal R := (Ideal.span {φ s * y}).comap φ
  have mem_iff {u y} : u ∈ J y ↔ φ s * y ∣ φ u := Ideal.mem_span_singleton
  have anti {y z} (dvd : y ∣ z) : J z ≤ J y :=
    fun _ hu ↦ mem_iff.2 ((mul_dvd_mul_left _ dvd).trans (mem_iff.1 hu))
  have steps (i) (le : i ≤ r + 1) : coheight (J (x (i + 1))) + i ≤ coheight (J (x 1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨dvd, not_dvd⟩ := dvd_and_not_dvd_iff.2 (chain (i + 1))
      obtain ⟨u, eq⟩ := integral (i + 2) (by omega)
      have lt : J (x (i + 1)) < J (x (i + 2)) := SetLike.lt_iff_le_and_exists.2
        ⟨anti dvd, u, by simpa [mem_iff, eq, mul_dvd_mul_iff_left (ne s)]⟩
      grw [← ih (by omega), ← coheight_add_one_le lt, Nat.cast_succ, ← add_assoc, add_right_comm]
  have below : a • J 1 ≤ J (x 1) := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [mem_iff, a_eq, mul_comm] using mul_dvd_mul (mem_iff.1 hu) (dvd_mul_left (x 1) (φ t))
  have length : coheight (a • J 1) = coheight (J 1) + r := by
    simpa only [r_eq, Ring.ord, Module.length_quotient] using Module.length_eq_add_of_exact _ _
      ((J 1).mulQuot_injective ha) (J 1).quotOfMul_surjective (J 1).exact_mulQuot_quotOfMul
  have finite : coheight (J 1) ≠ ⊤ := ne_top_of_le_ne_top (Ring.ord_ne_top s.2) <|
    (coheight_anti (by simp [mem_iff])).trans_eq Module.length_quotient.symm
  have le := calc coheight (J 1) + (r + 1 : ℕ)
    _ ≤ coheight (J (x (r + 2))) + (r + 1 : ℕ) := by grw [coheight_anti (anti (one_dvd _))]
    _ ≤ coheight (J (x 1)) := steps _ le_rfl
    _ ≤ coheight (J 1) + r := (coheight_anti below).trans_eq length
  exact r.not_succ_le_self (mod_cast (ENat.add_le_add_iff_left finite).1 le)

end Discrete

theorem Subring.exists_isPrincipalIdealRing_of_not_isUnit {K : Type*} [Field K] (R : Subring K)
    [IsNoetherianRing R] {t : R} (nonunit : ¬IsUnit t) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsPrincipalIdealRing (W.comap E.subtype) ∧
      (∀ r ∈ R, r ∈ E ∧ r ∈ W) ∧ W.valuation t < 1 := by
  let E := Subfield.closure (R : Set K)
  have R_le : R ≤ E.toSubring := Subfield.subset_closure
  let : Algebra R E := (inclusion R_le).toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective ..).2 (inclusion_injective R_le)
  have : IsFractionRing R E := .of_field _ _ fun z ↦ by
    obtain ⟨x, hx, y, hy, eq⟩ := Subfield.mem_closure_iff.1 z.2
    rw [closure_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext eq.symm⟩
  obtain ⟨𝔭, h𝔭⟩ := Ideal.nonempty_minimalPrimes (Ideal.span_singleton_ne_top nonunit)
  have := h𝔭.isPrime
  have t_mem : t ∈ 𝔭 := h𝔭.1.2 (Ideal.mem_span_singleton_self t)
  let A := Localization.subalgebra.ofField E _ 𝔭.primeCompl_le_nonZeroDivisors
  have := IsLocalization.isNoetherianRing 𝔭.primeCompl A inferInstance
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.2 <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 A]
    exact mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ 𝔭 h𝔭
  have := IsLocalization.AtPrime.isLocalRing A 𝔭
  obtain ⟨W, centre⟩ := (IsLocalRing.maximalIdeal A).exists_valuationSubring_lt_one_iff
    (algebraMap A K) (by simp)
  have above : (W.comap E.subtype).IsOver A := (centre · |>.1)
  have mem : algebraMap R A t ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 t).2 t_mem
  exact ⟨E, W, above.isPrincipalIdealRing, fun r hr ↦ ⟨R_le hr, above (algebraMap R A ⟨r, hr⟩)⟩,
    (centre _).2.2 mem⟩

open Pointwise in
theorem ValuationSubring.IsOver.exists_isPrincipalIdealRing {k K : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] {O : ValuationSubring K} (hO : O.IsOver k)
    {T : Set K} (finite : T.Finite) (one : 1 ∈ T) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsPrincipalIdealRing (W.comap E.subtype) ∧
      (∀ c, algebraMap k K c ∈ E ∧ algebraMap k K c ∈ W) ∧ T ⊆ E ∧
      ∀ a ∈ T, ∀ b ∈ T, W.valuation a ≤ W.valuation b ↔ O.valuation a ≤ O.valuation b := by
  let S := insert 0 (T / T)
  have finite_S : S.Finite := (finite.div finite).insert 0
  have subset : T ⊆ S := fun a ha ↦ .inr ⟨a, ha, 1, one, div_one a⟩
  let R := (Algebra.adjoin k (S / S ∩ O)).toSubring
  have : IsNoetherianRing R := isNoetherianRing_of_fg <|
    Subalgebra.fg_def.2 ⟨_, (finite_S.div finite_S).inter_of_left _, rfl⟩
  have R_le : R ≤ O.toSubring := Algebra.adjoin_le (S := hO.toSubalgebra) Set.inter_subset_right
  have quotient {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) : x / y ∈ R :=
    Algebra.subset_adjoin ⟨Set.div_mem_div hx hy, O.div_mem_of_valuation_le le⟩
  obtain ⟨δ, ⟨hδ, small⟩, largest⟩ :=
    Set.exists_max_image {x ∈ S | O.valuation x < 1} O.valuation (finite_S.sep _) ⟨0, by simp [S]⟩
  have δ_mem : δ ∈ R := by simpa using quotient hδ (subset one) (by simpa using small.le)
  have nonunit : ¬IsUnit (⟨δ, δ_mem⟩ : R) := fun unit ↦
    small.ne ((O.valuation_eq_one_iff _).1 (unit.map (Subring.inclusion R_le)))
  obtain ⟨E, W, principal, contains, lt_one⟩ := R.exists_isPrincipalIdealRing_of_not_isUnit nonunit
  have keeps_le {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) :
      W.valuation x ≤ W.valuation y := by
    obtain rfl | ne := eq_or_ne y 0
    · simpa using le
    · exact (W.valuation_le_iff_div_mem ne).2 (contains _ (quotient hx hy le)).2
  have keeps_lt {a b} (ha : a ∈ T) (hb : b ∈ T) (lt : O.valuation a < O.valuation b) :
      W.valuation a < W.valuation b := by
    have ne : b ≠ 0 := by simpa using lt.ne_zero
    have mem : a / b ∈ S := .inr (Set.div_mem_div ha hb)
    have le : W.valuation (a / b) ≤ W.valuation δ :=
      keeps_le mem hδ (largest _ ⟨mem, by simpa [div_lt_one₀, zero_lt_iff, ne]⟩)
    simpa [div_lt_one₀, zero_lt_iff, ne] using le.trans_lt lt_one
  refine ⟨E, W, principal, fun c ↦ contains _ (Subalgebra.algebraMap_mem _ c), fun a ha ↦ ?_,
    fun a ha b hb ↦ ⟨le_imp_le_of_lt_imp_lt (keeps_lt hb ha), keeps_le (subset ha) (subset hb)⟩⟩
  obtain le | le := le_total (O.valuation a) (O.valuation 1)
  · simpa using (contains _ (quotient (subset ha) (subset one) le)).1
  · simpa using (contains _ (quotient (subset one) (subset ha) le)).1

theorem IsValuativelyDominated.of_real_valuation {k K ι : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] [Finite ι] {a : K} {b : ι → K}
    (h : ∀ v : Valuation K ℝ≥0, (∀ c, v (algebraMap k K c) ≤ 1) → ∃ j, v a ≤ v (b j)) :
    IsValuativelyDominated k a b := by
  intro O hO
  let T := {1, a} ∪ Set.range b
  obtain ⟨E, W, principal, constants, subset, same⟩ :=
    hO.exists_isPrincipalIdealRing T.toFinite (by simp [T])
  obtain ⟨u, equiv⟩ := (W.comap E.subtype).valuation.exists_isEquiv_real
  obtain ⟨v, rfl⟩ := FunctionField.exists_valuation_comap_eq K u
  have le_iff {x y} (hx : x ∈ E) (hy : y ∈ E) : v x ≤ v y ↔ W.valuation x ≤ W.valuation y :=
    equiv.trans (W.isEquiv_valuation_comap _) ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨j, le⟩ := h v fun c ↦ by simpa [constants c] using le_iff (constants c).1 E.one_mem
  have ⟨ha, hb⟩ : a ∈ T ∧ b j ∈ T := by simp [T]
  exact ⟨j, by rwa [le_iff (subset ha) (subset hb), same _ ha _ hb] at le⟩

theorem Ideal.mem_integralClosure_of_forall_valuation {R : Type*} (S : Type*) [CommRing R]
    [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] {J : Ideal R}
    {a : R} (bound : ∀ v : Valuation S ℝ≥0, (∀ c, v (algebraMap R S c) ≤ 1) →
      ∃ b ∈ J, v (algebraMap R S a) ≤ v (algebraMap R S b)) : a ∈ J.integralClosure := by
  let φ := Algebra.ofId R (FractionRing S)
  obtain ⟨n, t, rfl⟩ : ∃ (n : ℕ) (t : Fin (n + 1) → R), span (Set.range t) = J := by
    obtain ⟨n, t, rfl⟩ := fg_iff_exists_fin_generating_family.1 J.fg_of_isNoetherianRing
    exact ⟨n, Fin.cons 0 t, by simp⟩
  have dominated : IsValuativelyDominated R (φ a) (φ ∘ t) := by
    refine .of_real_valuation fun v integral ↦ ?_
    obtain ⟨b, hb, le : v (φ a) ≤ v (φ b)⟩ := bound (v.comap (algebraMap S _)) integral
    obtain ⟨l, largest⟩ := Finite.exists_max fun l ↦ v (φ (t l))
    refine ⟨l, le.trans ?_⟩
    exact (v.comap φ.toRingHom).le_of_mem_span hb integral (Set.forall_mem_range.2 largest)
  set J := span (Set.range t)
  let image := Submodule.map φ.toLinearMap
  obtain ⟨_, N, le⟩ := dominated.eventually_span_mul_pow_le.exists
  have integral : image (span {a}) * (image (span {a}) ⊔ image J) ^ N ≤
      image J * (image (span {a}) ⊔ image J) ^ N := by
    have mem (l) : φ (t l) ∈ image J := ⟨_, subset_span ⟨l, rfl⟩, rfl⟩
    simpa only [image, span, Submodule.map_span, Set.image_singleton] using! le _ fun l _ ↦ mem l
  simp only [image, ← Submodule.map_mul, ← Submodule.map_pow, ← Submodule.map_sup,
    map_le_map_iff_of_injective (f := φ.toLinearMap) (FaithfulSMul.algebraMap_injective ..)]
    at integral
  have reduction : J.IsReduction (span {a} ⊔ J) :=
    ⟨le_sup_right, N, by rwa [pow_succ', sup_mul, sup_eq_right]⟩
  exact reduction.le_integralClosure (mem_sup_left (mem_span_singleton_self a))
