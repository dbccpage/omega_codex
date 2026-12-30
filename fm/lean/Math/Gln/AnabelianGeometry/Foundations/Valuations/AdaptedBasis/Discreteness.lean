import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.DiscreteValuationRings

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem irreducible_of_valuation_maximal_lt_one {F : Type} [Field F] (A : ValuationSubring F) {t : F} (ht1 : A.valuation t < 1)
    (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t) (ht0 : t ≠ 0)
    (htA : t ∈ A) : Irreducible (⟨t, htA⟩ : A) := by
  have hv0 : A.valuation t ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
  · exact (ne_of_lt ht1) ((A.valuation_eq_one_iff _).1 hu)
  · by_contra hne
    push_neg at hne
    have ha : A.valuation a < 1 :=
      (A.valuation_lt_one_or_eq_one a).resolve_right fun h => hne.1 ((A.valuation_eq_one_iff a).2 h)
    have hb : A.valuation b < 1 :=
      (A.valuation_lt_one_or_eq_one b).resolve_right fun h => hne.2 ((A.valuation_eq_one_iff b).2 h)
    have hab' : t = (a : F) * b := congrArg Subtype.val hab
    have h1 := htu _ ha
    have h2 := htu _ hb
    have h3 : A.valuation t ≤ A.valuation t * A.valuation t := by
      conv_lhs => rw [hab', map_mul]
      exact mul_le_mul' h1 h2
    have h4 : A.valuation t * A.valuation t < A.valuation t := by
      calc A.valuation t * A.valuation t < 1 * A.valuation t :=
            mul_lt_mul_of_pos_right ht1 (zero_lt_iff.2 hv0)
        _ = A.valuation t := one_mul _
    exact absurd (h3.trans_lt h4) (lt_irrefl _)

theorem discreteValuationBelow_holds : DiscreteValuationBelow := by
  intro F L _ _ _ V _ t ht0 ht1 htu
  let A := V.comap (algebraMap F L)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have htA : t ∈ A := A.mem_of_valuation_le_one _ ht1.le
  have htV : algebraMap F L t ∈ V := htA
  have hft0 : (⟨algebraMap F L t, htV⟩ : V) ≠ 0 := by
    intro h
    apply ht0
    have h' : algebraMap F L t = 0 := congrArg Subtype.val h
    exact (map_eq_zero_iff _ (algebraMap F L).injective).mp h'
  obtain ⟨m, u2, hu2⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hft0 hϖ
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero, mul_one] at hu2
    have hinv : (algebraMap F L t)⁻¹ ∈ V := by
      have : ((u2⁻¹ : Vˣ) : V) * ⟨algebraMap F L t, htV⟩ = 1 := by rw [hu2]; simp
      have h5 : ((u2⁻¹ : Vˣ) : L) * algebraMap F L t = 1 := congrArg Subtype.val this
      have h6 : (algebraMap F L t)⁻¹ = ((u2⁻¹ : Vˣ) : L) := by
        rw [inv_eq_of_mul_eq_one_left h5]
      rw [h6]; exact (u2⁻¹ : Vˣ).1.2
    have hinvA : t⁻¹ ∈ A := by
      show algebraMap F L t⁻¹ ∈ V
      rw [map_inv₀]; exact hinv
    have hv1 : A.valuation t = 1 :=
      (A.valuation_eq_one_iff ⟨t, htA⟩).mp
        (IsUnit.of_mul_eq_one (b := (⟨t⁻¹, hinvA⟩ : A)) (Subtype.ext (mul_inv_cancel₀ ht0)))
    exact absurd hv1 (ne_of_lt ht1)
  have key : ∀ n : ℕ, ∀ y : F, y ∈ A → y ≠ 0 → ∀ (u : Vˣ) (hy : algebraMap F L y ∈ V),
      (⟨algebraMap F L y, hy⟩ : V) = u * ϖ ^ n →
      ∃ k : ℕ, ∃ w : F, w ∈ A ∧ w⁻¹ ∈ A ∧ y = w * t ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hyA hy0 u hyV hyu
      by_cases hunit : y⁻¹ ∈ A
      · exact ⟨0, y, hyA, hunit, by simp⟩
      · have hvy : A.valuation y < 1 := by
          rcases (A.valuation_lt_one_or_eq_one ⟨y, hyA⟩) with h | h
          · exact h
          · exfalso; apply hunit
            apply A.mem_of_valuation_le_one
            rw [map_inv₀]; show (A.valuation y)⁻¹ ≤ 1; rw [show A.valuation y = 1 from h, inv_one]
        have hz : y / t ∈ A := by
          apply A.mem_of_valuation_le_one
          rw [map_div₀]
          have hvt0 : A.valuation t ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
          exact div_le_one_of_le₀ (htu y hvy) zero_le
        have hz0 : y / t ≠ 0 := div_ne_zero hy0 ht0
        have hzV : algebraMap F L (y / t) ∈ V := hz
        have hfz0 : (⟨algebraMap F L (y / t), hzV⟩ : V) ≠ 0 := by
          intro h
          apply hz0
          exact (map_eq_zero_iff _ (algebraMap F L).injective).mp (congrArg Subtype.val h)
        obtain ⟨n1, u1, hu1⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfz0 hϖ
        have hprod : (⟨algebraMap F L y, hyV⟩ : V) =
            (⟨algebraMap F L (y / t), hzV⟩ : V) * ⟨algebraMap F L t, htV⟩ := by
          apply Subtype.ext
          show algebraMap F L y = algebraMap F L (y / t) * algebraMap F L t
          rw [← map_mul, div_mul_cancel₀ y ht0]
        have heq : ((u1 * u2 : Vˣ) : V) * ϖ ^ (n1 + m) = u * ϖ ^ n := by
          rw [← hyu, hprod, hu1, hu2]; push_cast; ring
        have hn : n1 + m = n := IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ hϖ _ _ _ _ heq
        obtain ⟨k, w, hwA, hwi, hwk⟩ := ih n1 (by omega) (y / t) hz hz0 u1 hzV hu1
        refine ⟨k + 1, w, hwA, hwi, ?_⟩
        rw [pow_succ, ← mul_assoc, ← hwk, div_mul_cancel₀ y ht0]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨t, htA⟩, irreducible_of_valuation_maximal_lt_one A ht1 htu ht0 htA, fun {x} hx => ?_⟩
  have hx0 : (x : F) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxV : algebraMap F L (x : F) ∈ V := x.2
  have hfx0 : (⟨algebraMap F L (x : F), hxV⟩ : V) ≠ 0 := by
    intro h
    apply hx0
    exact (map_eq_zero_iff _ (algebraMap F L).injective).mp (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfx0 hϖ
  obtain ⟨k, w, hwA, hwi, hwk⟩ := key n x x.2 hx0 u hxV hu
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwk; exact hx hwk
  let wu : Aˣ := ⟨⟨w, hwA⟩, ⟨w⁻¹, hwi⟩, Subtype.ext (mul_inv_cancel₀ hw0), Subtype.ext (inv_mul_cancel₀ hw0)⟩
  refine ⟨k, wu, Subtype.ext ?_⟩
  show (t : F) ^ k * w = x
  rw [hwk, mul_comm]
