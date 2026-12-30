import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FixesRootsOfUnity
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statements

namespace PadicSections
namespace G

theorem tameInertiaGenerator_of_kummer_of_conjugate {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p)
    (hT : TameInertiaKummerElementExists E A r) (hY : ProInertiaConjugateToPower p E A r) : TameGeneratorAndFrattiniForm p E A r := by
  intro W hW
  obtain ⟨τ, t, s, ζ, hI, hR, hK⟩ := hT W hW
  obtain ⟨ht0, hunif, hsN⟩ := hK
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have hr : r.Prime := Fact.out
  have hvN : ∀ N : ℕ, W.valuation ((r ^ N : ℕ) : A) = 1 := valuation_natCast_prime_pow_eq_one W hr hrp
  have hfixζ : ∀ (N : ℕ) (x : A), x ^ (r ^ N) = 1 → ∀ g : GaloisClosureAutGroup E A, IsInertiaElement g W →
      g x = x := fun N x hx g hg =>
    inert_fix_root hg (pow_ne_zero _ hr.ne_zero) (hvN N) hx
  have hta : algebraMap E A t ≠ 0 := fun h =>
    ht0 ((map_eq_zero_iff _ (algebraMap E A).injective).mp h)
  have hs0 : ∀ N, s N ≠ 0 := by
    intro N h
    have := (hsN N).1
    rw [h, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
    exact hta this.symm
  have hτpow : ∀ (N k : ℕ), (τ ^ k) (s N) = ζ N ^ k * s N := by
    intro N k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow,
        hfixζ N (ζ N) (hsN N).2.1.pow_eq_one τ hI, (hsN N).2.2, pow_succ]
      ring
  have hK : IsUniformizerKummerDatum E A r W τ t s ζ := ⟨ht0, hunif, hsN⟩
  refine ⟨τ, ?_, hI, hR, hY W hW τ t s ζ hI hR hK, ?_⟩
  · intro h1
    have e := (hsN 1).2.2
    rw [h1, AlgEquiv.one_apply] at e
    have hz : ζ 1 = 1 := mul_right_cancel₀ (hs0 1) (e.symm.trans (one_mul _).symm)
    exact (hsN 1).2.1.ne_one (by rw [pow_one]; exact hr.one_lt) hz
  intro g hg
  obtain ⟨w1, hw1I, hw1P, b, hb⟩ :=
    hY W hW τ t s ζ hI hR hK _ (isInertiaElement_conj_of_fixes hI hg) (isProPrimeElement_conj hR g)
  have hconj : (w1 * g) * τ * (w1 * g)⁻¹ = w1 * (g * τ * g⁻¹) * w1⁻¹ := by group
  set h := w1 * g with hh
  have hinv : ∀ x : A, h (h⁻¹ x) = x := fun x => h.apply_symm_apply x
  have hkey : ∀ N : ℕ, h (ζ N) = ζ N ^ (PadicInt.appr b N) := by
    intro N
    have hS1 : (τ ^ (r ^ N)) (s N) = s N := by
      rw [hτpow, (hsN N).2.1.pow_eq_one, one_mul]
    have e1 := hb N (s N) hS1
    rw [← hconj, hτpow] at e1
    have hft : (h⁻¹ (s N)) ^ (r ^ N) = algebraMap E A t := by
      rw [← map_pow, (hsN N).1]; exact h⁻¹.commutes t
    set ξ := h⁻¹ (s N) * (s N)⁻¹ with hξd
    have hξ : ξ ^ (r ^ N) = 1 := by
      rw [hξd, mul_pow, hft, inv_pow, (hsN N).1, mul_inv_cancel₀ hta]
    have hhs : ξ * s N = h⁻¹ (s N) := by
      rw [hξd, mul_assoc, inv_mul_cancel₀ (hs0 N), mul_one]
    have e2 : (h * τ * h⁻¹) (s N) = h (ζ N) * s N := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hhs, map_mul, hfixζ N ξ hξ τ hI,
        (hsN N).2.2, mul_left_comm, map_mul, hhs, hinv]
    exact mul_right_cancel₀ (hs0 N) (e2.symm.trans e1)
  refine ⟨w1⁻¹, h, isInertiaElement_inv hw1I, ?_, ?_, b, ?_, ?_, ?_⟩
  · simpa using isProPrimeElement_zpow hw1P (-1)
  · rw [hh]; group
  · by_contra hnu
    rw [PadicInt.isUnit_iff] at hnu
    have hlt : ‖b‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one b) hnu
    rw [PadicInt.norm_lt_one_iff_dvd] at hlt
    have hap := PadicInt.appr_spec 1 b
    rw [Ideal.mem_span_singleton, pow_one] at hap
    have hd : (r : ℤ_[r]) ∣ ((PadicInt.appr b 1 : ℕ) : ℤ_[r]) := by
      have := dvd_sub hlt hap
      simpa using this
    have hd' : r ∣ PadicInt.appr b 1 := by
      have h2 : ‖(((PadicInt.appr b 1 : ℕ) : ℤ) : ℤ_[r])‖ < 1 := by
        rw [PadicInt.norm_lt_one_iff_dvd, Int.cast_natCast]; exact hd
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h2
      exact Int.natCast_dvd_natCast.mp h2
    have h1 := hkey 1
    rw [((hsN 1).2.1.pow_eq_one_iff_dvd _).mpr (by rw [pow_one]; exact hd'),
      map_eq_one_iff _ h.injective] at h1
    exact (hsN 1).2.1.ne_one (by rw [pow_one]; exact hr.one_lt) h1
  · intro N a ha _
    have := hb N a ha
    rwa [← hconj] at this
  · intro N z hz
    obtain ⟨i, -, hi⟩ := (hsN N).2.1.eq_pow_of_pow_eq_one hz
    rw [← hi, map_pow, hkey, ← pow_mul, ← pow_mul, mul_comm]

end G
end PadicSections
