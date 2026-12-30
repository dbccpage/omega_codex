import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.UniformizerBasis
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.CeilingIteration

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open WithZero

def UniformizerPowBall {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) (N : ℤ) : Set K := {x | w x ≤ exp (-N)}

section
variable {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {t : K} (ht : w t = exp (-1))
include ht

theorem valuation_uniformizer_zpow (k : ℤ) : w (t ^ k) = exp (-k) := by
  rw [map_zpow₀, ht, ← exp_zsmul, smul_eq_mul, mul_neg_one]

theorem zpow_mem_uniformizerPowBall (k : ℤ) : t ^ k ∈ UniformizerPowBall w k := by
  show w _ ≤ _; rw [valuation_uniformizer_zpow w ht]

theorem le_of_uniformizerPowBall_subset {a b : ℤ} (h : UniformizerPowBall w a ⊆ UniformizerPowBall w b) : b ≤ a := by
  have h1 : exp (-a) ≤ exp (-b) := by
    have := h (zpow_mem_uniformizerPowBall w ht a)
    rwa [UniformizerPowBall, Set.mem_setOf_eq, valuation_uniformizer_zpow w ht] at this
  have := exp_le_exp.1 h1; omega

theorem uniformizer_ne_zero_of_valuation : t ≠ 0 := by
  intro h; rw [h, map_zero] at ht; exact exp_ne_zero ht.symm

end

theorem mul_mem_uniformizerPowBall_add {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {a b : ℤ} {x z : K}
    (hx : x ∈ UniformizerPowBall w a) (hz : z ∈ UniformizerPowBall w b) : x * z ∈ UniformizerPowBall w (a + b) := by
  show w (x * z) ≤ exp (-(a + b))
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hx hz

theorem uniformizerPowBall_anti {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {a b : ℤ} (h : a ≤ b) :
    UniformizerPowBall w b ⊆ UniformizerPowBall w a := fun x hx =>
  le_trans hx (exp_le_exp.2 (by omega))

theorem eq_exp_log_of_ne_zero {z : ℤᵐ⁰} (hz : z ≠ 0) : z = exp (log z) := (exp_log hz).symm

section
variable {K : Type} [Field K] {q : ℕ} (hfr : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
  {y : K} (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (w : Valuation K ℤᵐ⁰) {t : K}
  (ht : w t = exp (-1))
include hfr

theorem psiConstantCoeff_sum (s : Finset (Fin q)) (f : Fin q → K) :
    PsiConstantCoeff hD hq (∑ i ∈ s, f i) = ∑ i ∈ s, PsiConstantCoeff hD hq (f i) :=
  map_sum (AddMonoidHom.mk' (PsiConstantCoeff hD hq) (psiConstantCoeff_add hfr hD hq)) f s

include ht

theorem exists_valuation_psiConstantCoeff_le (N : ℤ) : ∃ B : ℤ, ∀ x ∈ UniformizerPowBall w N, w (PsiConstantCoeff hD hq x) ≤ exp B := by
  set C : ℤ := ∑ j : Fin q, |log (w (PsiConstantCoeff hD hq (t ^ (j : ℕ))))|
  refine ⟨|N| + C, fun x hx => ?_⟩
  obtain ⟨d, rfl⟩ := exists_eq_sum_pow_mul_uniformizer_pow hfr hD hq w ht x
  rw [psiConstantCoeff_sum hfr hD hq]
  apply Valuation.map_sum_le
  intro j _
  rw [psiConstantCoeff_mul hfr hD hq, map_mul, exp_add]
  refine mul_le_mul' ?_ ?_
  · by_cases hd : d j = 0
    · rw [hd, map_zero]; exact zero_le
    · have hle := le_trans (valuation_term_le_valuation_sum_pow_mul_pow w ht d j) hx
      rw [map_mul, map_pow, map_pow, ht, eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hd), ← exp_nsmul,
        ← exp_nsmul, ← exp_add, exp_le_exp] at hle
      rw [eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hd), exp_le_exp]
      simp only [nsmul_eq_mul] at hle
      have hj : ((j : ℕ) : ℤ) < q := by exact_mod_cast j.2
      have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
      have hN1 : -N ≤ |N| := neg_le_abs N
      have hN2 : 0 ≤ |N| := abs_nonneg N
      by_contra hc
      push Not at hc
      nlinarith
  · set z := w (PsiConstantCoeff hD hq (t ^ (j : ℕ)))
    by_cases hz : z = 0
    · rw [hz]; exact zero_le
    · rw [eq_exp_log_of_ne_zero hz, exp_le_exp]
      exact le_trans (le_abs_self _)
        (Finset.single_le_sum (f := fun j : Fin q => |log (w (PsiConstantCoeff hD hq (t ^ (j : ℕ))))|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem psi_image_uniformizerPowBall : ∃ o : ℤ, ∀ N : ℤ,
    PsiConstantCoeff hD hq '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv q o N) := by
  classical
  set ψ := PsiConstantCoeff hD hq with hψ
  have hψ1 : ∀ a : K, ψ (a ^ q) = a := fun a => by
    have := psiConstantCoeff_mul hfr hD hq a 1
    rwa [mul_one, psiConstantCoeff_one hfr hD hq, mul_one] at this
  have hex : ∀ N : ℤ, ∃ M : ℤ, (∀ x ∈ UniformizerPowBall w N, w (ψ x) ≤ exp (-M)) ∧
      ∀ M', (∀ x ∈ UniformizerPowBall w N, w (ψ x) ≤ exp (-M')) → M' ≤ M := by
    intro N
    obtain ⟨B, hB⟩ := exists_valuation_psiConstantCoeff_le hfr hD hq w ht N
    obtain ⟨M, hM, hM2⟩ := Int.exists_greatest_of_bdd
      (P := fun M => ∀ x ∈ UniformizerPowBall w N, w (ψ x) ≤ exp (-M))
      ⟨|N|, fun M hM => by
        have hmem : (t ^ |N|) ^ q ∈ UniformizerPowBall w N := by
          show w _ ≤ _
          rw [map_pow, valuation_uniformizer_zpow w ht, ← exp_nsmul, exp_le_exp, nsmul_eq_mul]
          have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
          have := le_abs_self N
          have := abs_nonneg N
          nlinarith
        have := hM _ hmem
        rw [hψ1, valuation_uniformizer_zpow w ht, exp_le_exp] at this
        omega⟩
      ⟨-B, fun x hx => by rw [neg_neg]; exact hB x hx⟩
    exact ⟨M, hM, hM2⟩
  choose F hF1 hF2 using hex
  have key : ∀ N, ψ '' UniformizerPowBall w N = UniformizerPowBall w (F N) := by
    intro N
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hF1 N x hx
    · intro hu
      have hn : ¬ (∀ x ∈ UniformizerPowBall w N, w (ψ x) ≤ exp (-(F N + 1))) := fun h => by
        have := hF2 N _ h; omega
      push Not at hn
      obtain ⟨x, hx, hlt⟩ := hn
      have hle := hF1 N x hx
      have hne : w (ψ x) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
      have heq : w (ψ x) = exp (-(F N)) := by
        rw [eq_exp_log_of_ne_zero hne, exp_lt_exp] at hlt
        rw [eq_exp_log_of_ne_zero hne, exp_le_exp] at hle
        rw [eq_exp_log_of_ne_zero hne, exp_inj]; omega
      have hψx : ψ x ≠ 0 := (Valuation.ne_zero_iff w).1 hne
      set r := u / ψ x
      have hr : w r ≤ 1 := by
        show w (u / ψ x) ≤ 1
        rw [map_div₀, heq, div_eq_mul_inv, ← exp_neg, neg_neg]
        calc w u * exp (F N) ≤ exp (-(F N)) * exp (F N) := mul_le_mul_left hu _
          _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      refine ⟨r ^ q * x, ?_, ?_⟩
      · show w (r ^ q * x) ≤ exp (-N)
        rw [map_mul, map_pow]
        calc w r ^ q * w x ≤ 1 * exp (-N) := mul_le_mul' (pow_le_one' hr q) hx
          _ = exp (-N) := one_mul _
      · show ψ (r ^ q * x) = u
        rw [hψ, psiConstantCoeff_mul hfr hD hq, ← hψ]
        exact div_mul_cancel₀ u hψx
  have hmono : Monotone F := by
    intro N N' h
    apply le_of_uniformizerPowBall_subset w ht
    rw [← key, ← key]
    exact Set.image_mono (uniformizerPowBall_anti w h)
  have htq : w (t ^ q) = exp (-(q : ℤ)) := by
    rw [← zpow_natCast, valuation_uniformizer_zpow w ht]
  have htne := uniformizer_ne_zero_of_valuation w ht
  have hshift : ∀ N, ψ '' UniformizerPowBall w (N + q) = UniformizerPowBall w (F N + 1) := by
    intro N
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x / t ^ q ∈ UniformizerPowBall w N := by
        have h1 : (t ^ q)⁻¹ ∈ UniformizerPowBall w (-(q : ℤ)) := by
          show w _ ≤ _; rw [map_inv₀, htq, ← exp_neg]
        have := mul_mem_uniformizerPowBall_add w hx h1
        rwa [add_neg_cancel_right, ← div_eq_mul_inv] at this
      have e : x = t ^ q * (x / t ^ q) := by field_simp
      rw [e, hψ, psiConstantCoeff_mul hfr hD hq, ← hψ, add_comm]
      have h2 : ψ (x / t ^ q) ∈ UniformizerPowBall w (F N) := by rw [← key]; exact ⟨_, hx', rfl⟩
      have h3 : t ∈ UniformizerPowBall w 1 := by show w t ≤ _; rw [ht]
      exact mul_mem_uniformizerPowBall_add w h3 h2
    · intro hu
      have hu' : u / t ∈ UniformizerPowBall w (F N) := by
        have h1 : t⁻¹ ∈ UniformizerPowBall w (-1) := by
          show w _ ≤ _; rw [map_inv₀, ht, ← exp_neg]
        have := mul_mem_uniformizerPowBall_add w hu h1
        rwa [add_neg_cancel_right, ← div_eq_mul_inv] at this
      rw [← key] at hu'
      obtain ⟨x, hx, hxe⟩ := hu'
      refine ⟨t ^ q * x, ?_, ?_⟩
      · have h1 : t ^ q ∈ UniformizerPowBall w (q : ℤ) := by show w _ ≤ _; rw [htq]
        have := mul_mem_uniformizerPowBall_add w h1 hx
        rwa [add_comm] at this
      · show ψ (t ^ q * x) = u
        rw [hψ, psiConstantCoeff_mul hfr hD hq, ← hψ, hxe]
        field_simp
  have hF : ∀ N, F (N + q) = F N + 1 := by
    intro N
    have e : UniformizerPowBall w (F (N + q)) = UniformizerPowBall w (F N + 1) := by rw [← key, hshift]
    exact le_antisymm (le_of_uniformizerPowBall_subset w ht e.ge) (le_of_uniformizerPowBall_subset w ht e.le)
  obtain ⟨o, ho⟩ := exists_eq_ceilSubDiv_of_monotone q hq F hmono hF
  exact ⟨o, fun N => by rw [key, ho]⟩

end

end Hzk
end G
end PadicSections
