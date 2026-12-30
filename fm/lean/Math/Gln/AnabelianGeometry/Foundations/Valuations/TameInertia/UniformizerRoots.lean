import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.KummerExponents

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFixesRootsOfUnity

open TameInertiaKummerExponent

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem charP_of {p : ℕ} {ka : Type} [Field ka] [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) :
    CharP A p := by
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  exact charP_of_injective_ringHom (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p

theorem fix_root {p : ℕ} {ka : Type} [Field ka] [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A)
    {r : ℕ} (hr : r.Prime) (hrp : r ≠ p) {W : ValuationSubring A} {x : GaloisClosureAutGroup E A}
    (hx : IsInertiaElement x W) (N : ℕ) {ζ : A} (hζ : ζ ^ (r ^ N) = 1) : x ζ = ζ := by
  have : Fact p.Prime := ⟨hS.1⟩
  have := charP_of hS
  exact inert_fix_root hx (pow_ne_zero _ hr.ne_zero) (valuation_natCast_prime_pow_eq_one W hr hrp N) hζ

theorem s_ne {n : ℕ} (hn : 0 < n) {t : E} (ht : t ≠ 0) {s : A} (hs : s ^ n = algebraMap E A t) :
    s ≠ 0 := by
  have ht' : algebraMap E A t ≠ 0 := (map_ne_zero_iff _ (algebraMap E A).injective).mpr ht
  rintro rfl
  rw [zero_pow hn.ne'] at hs
  exact ht' hs.symm

theorem kummer_conj {p : ℕ} {ka : Type} [Field ka] [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A)
    {r : ℕ} (hr : r.Prime) (hrp : r ≠ p) {W : ValuationSubring A} {τ g : GaloisClosureAutGroup E A} {t : E}
    {s ζ : ℕ → A} (hg : IsInertiaElement g W) (hτI : IsInertiaElement τ W) (hK : IsUniformizerKummerDatum E A r W τ t s ζ) :
    IsUniformizerKummerDatum E A r W (g * τ * g⁻¹) t s ζ := by
  obtain ⟨ht0, hv, hsN⟩ := hK
  refine ⟨ht0, hv, fun N => ⟨(hsN N).1, (hsN N).2.1, ?_⟩⟩
  have h := conj_act (pow_pos hr.pos N) ht0 (hsN N).1 (hsN N).2.1
    (fix_root hS hr hrp hg N (hsN N).2.1.pow_eq_one)
    (fix_root hS hr hrp hτI N (hsN N).2.1.pow_eq_one) (a := 1)
    (by rw [zpow_one]; exact (hsN N).2.2)
  rw [h, zpow_one]

theorem kill {p : ℕ} {ka : Type} [Field ka] [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) {r : ℕ}
    [Fact r.Prime] (hrp : r ≠ p) {W : ValuationSubring A} (hW : W ≠ ⊤) {τ : GaloisClosureAutGroup E A} {t : E}
    {s ζ : ℕ → A} (hτI : IsInertiaElement τ W) (hτR : IsProPrimeElement r τ) (hK : IsUniformizerKummerDatum E A r W τ t s ζ)
    {x : GaloisClosureAutGroup E A} (hxI : IsInertiaElement x W) (hxR : IsProPrimeElement r x) (hx : ∀ N, x (s N) = s N) :
    x = 1 := by
  have hr : r.Prime := Fact.out
  obtain ⟨w, hwI, -, b, hb⟩ := proInertiaConjugacyOfFunctionField_holds p ka E A r hS hrp W hW τ t s ζ hτI hτR hK x hxI hxR
  obtain ⟨ht0, -, hsN⟩ := hK
  have hpos : ∀ N, 0 < r ^ N := fun N => pow_pos hr.pos N
  have hy : ∀ N, (w * x * w⁻¹) (s N) = s N := by
    intro N
    have h := conj_act (hpos N) ht0 (hsN N).1 (hsN N).2.1
      (fix_root hS hr hrp hwI N (hsN N).2.1.pow_eq_one)
      (fix_root hS hr hrp hxI N (hsN N).2.1.pow_eq_one) (a := 0)
      (by rw [zpow_zero, one_mul, hx N])
    rw [h, zpow_zero, one_mul]
  have happr : ∀ N, PadicInt.appr b N = 0 := by
    intro N
    have hζ0 : ζ N ≠ 0 := (hsN N).2.1.ne_zero (hpos N).ne'
    have hτz : τ (ζ N) = ζ N := fix_root hS hr hrp hτI N (hsN N).2.1.pow_eq_one
    have hτs : τ (s N) = ζ N ^ (1 : ℤ) * s N := by rw [zpow_one]; exact (hsN N).2.2
    have hfix : (τ ^ (r ^ N)) (s N) = s N := by
      rw [act_pow hτz hζ0 hτs, one_mul, zpow_natCast, (hsN N).2.1.pow_eq_one, one_mul]
    have e := hb N (s N) hfix
    rw [hy N, act_pow hτz hζ0 hτs, one_mul, zpow_natCast] at e
    have hs0 : s N ≠ 0 := s_ne (hpos N) ht0 (hsN N).1
    have h1 : ζ N ^ PadicInt.appr b N = 1 :=
      mul_right_cancel₀ hs0 (e.symm.trans (one_mul _).symm)
    have hd := ((hsN N).2.1.pow_eq_one_iff_dvd _).mp h1
    exact Nat.eq_zero_of_dvd_of_lt hd (PadicInt.appr_lt b N)
  have hy1 : w * x * w⁻¹ = 1 := by
    ext a
    obtain ⟨N, hN⟩ := hτR a
    rw [hb N a hN, happr N, pow_zero]
  calc x = w⁻¹ * (w * x * w⁻¹) * w := by group
    _ = 1 := by rw [hy1]; group

end InertiaFixesRootsOfUnity
end G
end PadicSections
