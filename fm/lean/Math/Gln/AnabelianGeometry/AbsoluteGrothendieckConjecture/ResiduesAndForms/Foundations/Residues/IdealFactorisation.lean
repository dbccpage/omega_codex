import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem bridge_le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx1 : x < 1) :
    x ≤ WithZero.exp (-1 : ℤ) := by
  rw [← WithZero.exp_log hx0] at hx1 ⊢
  rw [WithZero.exp_le_exp]
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx1
  omega

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower

theorem bridge_dedekind : IsDedekindDomain (integralClosure k[X] F) :=
  integralClosure.isDedekindDomain k[X] (RatFunc k) F

attribute [local instance] bridge_dedekind

theorem bridge_val_eq (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {t : F} (ht : IsUnif V t) (b : integralClosure k[X] F) (hb : b ≠ 0) :
    V.1.valuation (b : F) = V.1.valuation t ^
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).count (places_P k V.1) := by
  have : IsFractionRing (integralClosure k[X] F) F :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) F
      (integralClosure k[X] F)
  have hO : ∀ a : integralClosure k[X] F, (a : F) ∈ V.1 := fun a =>
    integralClosure_le V (places_not_infty_of_liesOver V hp hirr hV) a.2
  have hPprime := places_P_isPrime V.1 hO
  have hpO : algebraMap k[X] (integralClosure k[X] F) p ∈ places_P k V.1 :=
    (places_mem_P V.1 hO _).mpr hV
  have hP0 : places_P k V.1 ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpO
    have := congrArg (fun z : integralClosure k[X] F => (z : F)) hpO
    simp only [ZeroMemClass.coe_zero] at this
    have h2 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) = 0 := this
    rw [map_eq_zero_iff _ (algebraMap (RatFunc k) F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))] at h2
    exact hirr.ne_zero h2
  let Q : IsDedekindDomain.HeightOneSpectrum (integralClosure k[X] F) :=
    ⟨places_P k V.1, hPprime, hP0⟩
  set w := Q.valuation F with hw
  have hcoe : ∀ s : integralClosure k[X] F, algebraMap (integralClosure k[X] F) F s = (s : F) :=
    fun _ => rfl
  have hwle : ∀ s : integralClosure k[X] F, w (s : F) ≤ 1 := fun s => by
    rw [← hcoe]; exact Q.valuation_le_one (K := F) s
  have hwlt : ∀ s : integralClosure k[X] F, w (s : F) < 1 ↔ s ∈ places_P k V.1 := fun s => by
    rw [← hcoe]; exact Q.valuation_lt_one_iff_mem (K := F) s
  have hw1 : ∀ s : integralClosure k[X] F, s ∉ places_P k V.1 → w (s : F) = 1 := fun s hs =>
    le_antisymm (hwle s) (not_lt.mp fun h => hs ((hwlt s).1 h))
  have hv1 : ∀ s : integralClosure k[X] F, s ∉ places_P k V.1 → V.1.valuation (s : F) = 1 :=
    fun s hs => le_antisymm ((V.1.valuation_le_one_iff _).mpr (hO s))
      (not_lt.mp fun hlt => hs ((places_mem_P V.1 hO s).mpr hlt))
  have heq : ∀ a : F, V.1.valuation a ≤ 1 ↔ w a ≤ 1 := by
    intro a
    rw [V.1.valuation_le_one_iff]
    constructor
    · intro haV
      obtain ⟨b', s, hs, hbs⟩ := (places_char V.1 hO hP0 a).1 haV
      have e1 : w a * w (s : F) = w (b' : F) := by rw [← map_mul, hbs]
      rw [hw1 s hs, mul_one] at e1
      rw [e1]; exact hwle b'
    · intro hwa
      by_cases ha : a = 0
      · rw [ha]; exact V.1.zero_mem
      rcases mem_or_inv_mem_localization_integralClosure (places_P k V.1) hP0 a with hc | ⟨b', s, hs, hbs⟩
      · exact (places_char V.1 hO hP0 a).2 hc
      · by_cases hb' : b' ∈ places_P k V.1
        · exfalso
          have e1 : w a⁻¹ * w (s : F) = w (b' : F) := by rw [← map_mul, hbs]
          rw [hw1 s hs, mul_one] at e1
          have e2 : w a * w a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
          rw [e1] at e2
          have : w a * w (b' : F) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' hwa) ((hwlt b').2 hb')
          rw [e2] at this
          exact lt_irrefl _ this
        · refine (places_char V.1 hO hP0 a).2 ⟨s, b', hb', ?_⟩
          rw [← hbs, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hequiv : V.1.valuation.IsEquiv w := Valuation.isEquiv_of_val_le_one heq
  have hlt_iff : ∀ a : F, V.1.valuation a < 1 ↔ w a < 1 := by
    intro a
    have := (hequiv 1 a).not
    rw [not_le, not_le, map_one, map_one] at this
    exact this
  set n := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).count (places_P k V.1)
    with hn
  have hspan : Ideal.span {b} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hb
  have hirrP : Irreducible (places_P k V.1) :=
    (Ideal.prime_of_isPrime hP0 hPprime).irreducible
  have hemult : emultiplicity Q.asIdeal (Ideal.span {b}) = n := by
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirrP hspan,
      normalize_eq]
  have hwb : w (b : F) = WithZero.exp (-(n : ℤ)) := by
    rw [← hcoe, Q.valuation_of_algebraMap]
    apply le_antisymm
    · rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_exp_iff_le_emultiplicity, hemult]
    · rw [IsDedekindDomain.HeightOneSpectrum.exp_le_intValuation_iff_emultiplicity_le, hemult]
  obtain ⟨π, hπ⟩ := Q.valuation_exists_uniformizer F
  have hwbπ : w (b : F) = w (π ^ n) := by
    rw [hwb, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hvbπ : V.1.valuation (b : F) = V.1.valuation (π ^ n) :=
    le_antisymm ((hequiv _ _).2 hwbπ.le) ((hequiv _ _).2 hwbπ.ge)
  have hπlt : V.1.valuation π < 1 := by
    rw [hlt_iff, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have htπ : V.1.valuation t ≤ V.1.valuation π := by
    have hwt : w t < 1 := (hlt_iff t).1 ht.2.1
    have hwt0 : w t ≠ 0 := by simpa using ht.1
    have := bridge_le_exp_neg_one hwt0 hwt
    rw [← hπ] at this
    exact (hequiv _ _).2 this
  have hπt : V.1.valuation π ≤ V.1.valuation t := ht.2.2 π hπlt
  rw [hvbπ, map_pow, le_antisymm hπt htπ]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
