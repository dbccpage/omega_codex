import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.RiemannRochSymmetry
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.NumeratorCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.TwistedZetaSeries

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem zetaRationalityFunctionalEquation_of (hD1 : ExistsDivisorDegreeOne) (hBase : Base) (hFin : FunctionFieldDivisorFiniteness) : ZetaRationalityFunctionalEquation := by
  intro ka K _ _ _ _ hF g K0 om hWD
  have hbase := hBase ka K hF
  have hfp := hFin ka K hF
  obtain ⟨D1, hD1d⟩ := hD1 ka K hF
  have hd : ∀ v : B.HPlace ka K, 1 ≤ v.deg := fun v => (hbase.2.2.2.2.2.2.1 v).1
  set q : ℚ := (Nat.card ka : ℚ) with hqdef
  have hq0 : q ≠ 0 := by rw [hqdef]; exact_mod_cast (Nat.card_pos (α := ka)).ne'
  have hq1 : q ≠ 1 := by
    rw [hqdef]; exact_mod_cast (Finite.one_lt_card (α := ka)).ne'
  set h : ℚ := ((divisorClassesOfDegree hbase hfp 0).card : ℚ) with hh
  set N : ℤ → ℚ := fun k => (effectiveDivisorCount ka K k : ℚ) with hNdef
  set S : ℤ → ℚ := fun k => (divisorClassPowerSum hbase hfp k : ℚ) with hSdef
  have hN : ∀ k, (q - 1) * N k = S k - h := by
    intro k
    have := card_sub_one_mul_effectiveCount_eq hbase hfp k
    rw [card_divisorClassesOfDegree_eq_card_zero hbase hfp hD1d k] at this
    have := congrArg (fun x : ℤ => (x : ℚ)) this
    simpa [hNdef, hSdef, hh, hqdef] using this
  have hneg : ∀ k, k < 0 → S k = h := by
    intro k hk
    have := divisorClassPowerSum_of_neg hbase hfp hk
    rw [card_divisorClassesOfDegree_eq_card_zero hbase hfp hD1d k] at this
    simp [hSdef, hh, this]
  have hrr : ∀ k, q ^ g * S k = q ^ (k + 1) * S (2 * g - 2 - k) := fun k => divisorClassPowerSum_riemannRoch_symm hbase hfp hWD k
  have hg0 : 0 ≤ g := by
    have hr := hWD.2.2.2.2.2.2.2 0
    rw [hbase.2.2.2.1, divisor_deg_zero₄, sub_zero] at hr
    push_cast at hr
    have : (0 : ℤ) ≤ Module.finrank ka (B.LSp K0) := Nat.cast_nonneg _
    linarith
  obtain ⟨gn, hgn⟩ : ∃ gn : ℕ, g = gn := ⟨g.toNat, (Int.toNat_of_nonneg hg0).symm⟩
  set a : ℕ → ℤ := fun n => (effectiveDivisorCount ka K n : ℤ) - ((Nat.card ka : ℤ) + 1) * effectiveDivisorCount ka K ((n : ℤ) - 1) +
    (Nat.card ka : ℤ) * effectiveDivisorCount ka K ((n : ℤ) - 2) with hadef
  have hcast : ∀ n : ℕ, (a n : ℚ) = N n - (q + 1) * N (n - 1) + q * N (n - 2) := by
    intro n; simp [hadef, hNdef, hqdef]
  refine ⟨hg0, a, fun n => rfl, ?_, ?_, ?_⟩
  · have h0 : effectiveDivisorCount ka K 0 = 1 := by
      unfold effectiveDivisorCount
      have : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = 0} = {0} := by
        ext E
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact divisor_eq_zero_of_nonneg_of_deg_eq_zero₃ hd h1 h2
        · rintro rfl; exact ⟨le_refl _, divisor_deg_zero₄⟩
      rw [this, Set.ncard_singleton]
    simp [hadef, h0, effectiveDivisorCount_of_neg (ka := ka) (K := K) (by norm_num : (-1 : ℤ) < 0),
      effectiveDivisorCount_of_neg (ka := ka) (K := K) (by norm_num : (-2 : ℤ) < 0)]
  · intro n hn
    have := zeta_numerator_coeff_eq_zero_of_two_mul_genus_lt hq0 hq1 hN hneg hrr (n : ℤ) hn
    rw [← hcast] at this
    exact_mod_cast this
  · intro n hn
    have ht : (((2 * g - n).toNat : ℕ) : ℤ) = 2 * g - n := Int.toNat_of_nonneg (by omega)
    have hfe := zeta_numerator_coeff_functional_equation hq0 hq1 hN hrr (n : ℤ)
    rw [← hcast] at hfe
    have h2 := hcast (2 * g - n).toNat
    rw [ht] at h2
    have hqg : q ^ g = q ^ gn := by rw [hgn, zpow_natCast]
    rw [← h2, hqg, zpow_natCast] at hfe
    have hgt : g.toNat = gn := by rw [hgn]; simp
    rw [hgt]
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact hfe

end FunctionFieldLFunctionRoots
end G
end PadicSections
