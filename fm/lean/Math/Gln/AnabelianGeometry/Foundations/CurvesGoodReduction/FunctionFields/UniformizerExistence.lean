import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.ResidueNorm
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerFiniteIndex

noncomputable section

universe u

namespace PadicSections
namespace V

open B Polynomial

section

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem Sec4RUnifB_mem_of_integral (V : ValuationSubring F) {A : Type*} [CommRing A]
    [Algebra A F] (hA : ∀ c : A, algebraMap A F c ∈ V) (a : F) (ha : IsIntegral A a) :
    a ∈ V := by
  by_contra hnot
  have h1 : 1 < V.valuation a := by
    rw [← not_le, V.valuation_le_one_iff]; exact hnot
  obtain ⟨p, hmon, hev⟩ := ha
  have hsum := hmon.as_sum
  rw [hsum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hev
  generalize p.natDegree = m at hev
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hev
    simp at hev
  have heq : a ^ m = -∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap A F) a
      (Polynomial.C (p.coeff i) * Polynomial.X ^ i) := eq_neg_of_add_eq_zero_left hev
  have hpos : 0 < V.valuation a := lt_trans zero_lt_one h1
  have hle : V.valuation (∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap A F) a
      (Polynomial.C (p.coeff i) * Polynomial.X ^ i)) ≤ V.valuation a ^ (m - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow]
    have hc : V.valuation (algebraMap A F (p.coeff i)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hA _)
    have hi' : i ≤ m - 1 := by
      have := Finset.mem_range.1 hi; omega
    calc V.valuation (algebraMap A F (p.coeff i)) * V.valuation a ^ i ≤ 1 * V.valuation a ^ i :=
          by gcongr
      _ = V.valuation a ^ i := one_mul _
      _ ≤ V.valuation a ^ (m - 1) := pow_le_pow_right₀ h1.le hi'
  have hlt : V.valuation a ^ (m - 1) < V.valuation a ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hpos _) h1
  have := congrArg V.valuation heq
  rw [Valuation.map_neg, map_pow] at this
  exact absurd (this ▸ hle) (not_le.2 hlt)

end


section

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def Sec4RUnifB_phi (V : ValuationSubring F) (hK : ∀ c : K, algebraMap K F c ∈ V) (y : F)
    (hyV : y ∈ V) : K[X] →+* V :=
  Polynomial.eval₂RingHom ((algebraMap K F).codRestrict V hK) ⟨y, hyV⟩

theorem Sec4RUnifB_phi_val (V : ValuationSubring F) (hK : ∀ c : K, algebraMap K F c ∈ V)
    (y : F) (hyV : y ∈ V) (q : K[X]) :
    ((Sec4RUnifB_phi V hK y hyV q : V) : F) = aeval y q := by
  unfold Sec4RUnifB_phi
  rw [Polynomial.coe_eval₂RingHom, aeval_def]
  have := Polynomial.hom_eval₂ q ((algebraMap K F).codRestrict V hK) (V.subtype) ⟨y, hyV⟩
  exact this

theorem Sec4RUnifB_disc (V : ValuationSubring F) (hK : ∀ c : K, algebraMap K F c ∈ V)
    (hV : V ≠ ⊤) (y : F) (hyV : y ∈ V) (hy : Transcendental K y) (L : IntermediateField K F)
    (hL : L ≤ IntermediateField.adjoin K {y}) [Algebra.IsAlgebraic L F] :
    ∃ π : F, π ≠ 0 ∧ V.valuation π < 1 ∧
      ∀ c ∈ L, V.valuation c < 1 → V.valuation c ≤ V.valuation π := by
  classical
  let φ := Sec4RUnifB_phi V hK y hyV
  let I : Ideal K[X] := Ideal.comap φ (IsLocalRing.maximalIdeal V)
  have hmem : ∀ q, q ∈ I ↔ V.valuation (aeval y q) < 1 := by
    intro q
    rw [Ideal.mem_comap, ← Sec4RUnifB_phi_val V hK y hyV q]
    exact V.valuation_lt_one_iff _
  have hle1 : ∀ q : K[X], V.valuation (aeval y q) ≤ 1 := fun q =>
    (V.valuation_le_one_iff _).2 (by rw [← Sec4RUnifB_phi_val V hK y hyV q]; exact (φ q).2)
  have hne0 : ∀ q : K[X], q ≠ 0 → aeval y q ≠ 0 := fun q hq h0 => hy ⟨q, hq, h0⟩
  have hfrac : ∀ c ∈ L, ∃ r s : K[X], c = aeval y r / aeval y s := fun c hc =>
    (IntermediateField.mem_adjoin_simple_iff K c).1 (hL hc)
  have hI0 : I ≠ ⊥ := by
    intro hI
    have h1 : ∀ q : K[X], q ≠ 0 → V.valuation (aeval y q) = 1 := by
      intro q hq
      refine le_antisymm (hle1 q) (not_lt.1 fun hlt => hq ?_)
      have : q ∈ I := (hmem q).2 hlt
      rw [hI] at this
      exact (Submodule.mem_bot _).1 this
    have hLV : ∀ c : L, algebraMap L F c ∈ V := by
      intro c
      obtain ⟨r, s, hrs⟩ := hfrac c c.2
      refine (V.valuation_le_one_iff _).1 ?_
      change V.valuation (c : F) ≤ 1
      rw [hrs, map_div₀]
      by_cases hs : s = 0
      · rw [hs, map_zero, map_zero, div_zero]; exact zero_le
      · rw [h1 s hs, div_one]; exact hle1 r
    exact hV (eq_top_iff.2 fun a _ =>
      Sec4RUnifB_mem_of_integral V hLV a (Algebra.IsIntegral.isIntegral a))
  have hIp : I.IsPrime := Ideal.comap_isPrime φ _
  set π0 := Submodule.IsPrincipal.generator I with hπ0def
  have hπ0p : Prime π0 := Submodule.IsPrincipal.prime_generator_of_isPrime I hI0
  have hIspan : I = Ideal.span {π0} := (Ideal.span_singleton_generator I).symm
  set γ := V.valuation (aeval y π0) with hγ
  have hγ1 : γ < 1 := (hmem π0).1 (Submodule.IsPrincipal.generator_mem I)
  have hπ0ne : aeval y π0 ≠ 0 := hne0 π0 hπ0p.ne_zero
  have hγ0 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0ne)
  have hpow : ∀ q : K[X], q ≠ 0 → ∃ k : ℕ, V.valuation (aeval y q) = γ ^ k := by
    intro q hq
    obtain ⟨k, a, hna, hqa⟩ := WfDvdMonoid.max_power_factor hq hπ0p.irreducible
    refine ⟨k, ?_⟩
    have ha1 : V.valuation (aeval y a) = 1 := by
      refine le_antisymm (hle1 a) (not_lt.1 fun hlt => hna ?_)
      have : a ∈ I := (hmem a).2 hlt
      rw [hIspan] at this
      exact Ideal.mem_span_singleton.1 this
    rw [hqa, map_mul, map_mul, ha1, mul_one, map_pow, map_pow]
  refine ⟨aeval y π0, hπ0ne, hγ1, fun c hc hc1 => ?_⟩
  obtain ⟨r, s, hrs⟩ := hfrac c hc
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]; exact zero_le
  have hsy : aeval y s ≠ 0 := by
    intro h0; rw [h0, div_zero] at hrs; exact hc0 hrs
  have hry : aeval y r ≠ 0 := by
    intro h0; rw [h0, zero_div] at hrs; exact hc0 hrs
  have hs0 : s ≠ 0 := by rintro rfl; exact hsy (map_zero _)
  have hr0 : r ≠ 0 := by rintro rfl; exact hry (map_zero _)
  obtain ⟨k1, hk1⟩ := hpow r hr0
  obtain ⟨k2, hk2⟩ := hpow s hs0
  have hvc : V.valuation c = γ ^ ((k1 : ℤ) - k2) := by
    rw [hrs, map_div₀, hk1, hk2, zpow_sub₀ hγ0.ne', zpow_natCast, zpow_natCast]
  rw [hvc] at hc1 ⊢
  by_cases he : (k1 : ℤ) - k2 ≤ 0
  · have := zpow_le_zpow_right_of_le_one₀ hγ0 hγ1.le he
    rw [zpow_zero] at this
    exact absurd (this.trans_lt hc1) (lt_irrefl _)
  · have := zpow_le_zpow_right_of_le_one₀ hγ0 hγ1.le (show (1 : ℤ) ≤ (k1 : ℤ) - k2 by omega)
    rwa [zpow_one] at this

end


theorem Sec4RUnifB_unif : ExistsUniformizerAnyField.{u} := by
  classical
  intro K F _ _ _ hF V
  obtain ⟨⟨s, hs⟩, ⟨x, hxt, hxalg⟩, -⟩ := hF
  let L : IntermediateField K F := IntermediateField.adjoin K {x}
  have hyex : ∃ y : F, y ∈ V.1 ∧ Transcendental K y ∧ x ∈ IntermediateField.adjoin K {y} := by
    by_cases hx : x ∈ V.1
    · exact ⟨x, hx, hxt, IntermediateField.mem_adjoin_simple_self K x⟩
    · refine ⟨x⁻¹, (V.1.mem_or_inv_mem x).resolve_left hx,
        fun h => hxt (IsAlgebraic.inv_iff.1 h), ?_⟩
      have := (IntermediateField.adjoin K {x⁻¹}).inv_mem
        (IntermediateField.mem_adjoin_simple_self K x⁻¹)
      rwa [inv_inv] at this
  obtain ⟨y, hyV, hyt, hxy⟩ := hyex
  have hL : L ≤ IntermediateField.adjoin K {y} :=
    IntermediateField.adjoin_simple_le_iff.2 hxy
  have : Algebra.IsAlgebraic L F := hxalg
  let E : IntermediateField L F := IntermediateField.adjoin L (s : Set F)
  have : FiniteDimensional L E :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  have hE : E = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have hle : IntermediateField.adjoin K (s : Set F) ≤ E.restrictScalars K :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L (s : Set F))
    have ha : a ∈ IntermediateField.adjoin K (s : Set F) := by rw [hs]; trivial
    exact hle ha
  have : FiniteDimensional L (⊤ : IntermediateField L F) := hE ▸ inferInstance
  have : FiniteDimensional L F :=
    LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  obtain ⟨π, hπ0, hπ1, hπ⟩ := Sec4RUnifB_disc V.1 V.2.1 V.2.2 y hyV hyt L hL
  obtain ⟨t, ht1, ht⟩ := Sec4RUnifA_unif L V.1 hπ0 hπ1 hπ
  exact ⟨t, ht1, ht⟩

end V
end PadicSections
