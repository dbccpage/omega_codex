import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.UniformizerRoots
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main

noncomputable section

namespace PadicSections
namespace G
namespace InertiaProPrimePart

open TameInertiaKummerExponent InertiaFixesRootsOfUnity

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem tameKummerElementOfPrime_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]
    (r : ℕ) : TameKummerElementOfPrime p ka E A r :=
  tau_of_parts2 p ka E A r (closurePlaceHasUniformizer_holds p ka E A)
    (kummer_inertiaMovesUniformizerRoots_of_conjugate_of_parameter r (placesConjugateOverIntermediate_holds p ka E A) (uniformizerStaysParameter_holds p ka E A))
    (proPartKeepsRootActionOfPrime_holds p ka E A r)

theorem wild_fix {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) {w : GaloisClosureAutGroup E A}
    (hw : IsProPrimeElement p w) {s ζ : A} {N : ℕ} (hζ : IsPrimitiveRoot ζ (r ^ N)) (hz : w ζ = ζ)
    {c : ℤ} (hc : w s = ζ ^ c * s) : w s = ζ ^ (0 : ℤ) * s := by
  rw [zpow_zero, one_mul]
  by_cases hs0 : s = 0
  · rw [hs0, map_zero]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hr.ne_zero)
  obtain ⟨m, hm⟩ := hw s
  rw [act_pow hz hζ0 hc] at hm
  have h1 : ζ ^ (c * ((p ^ m : ℕ) : ℤ)) = 1 :=
    mul_right_cancel₀ hs0 (hm.trans (one_mul _).symm)
  have hd := (hζ.zpow_eq_one_iff_dvd _).mp h1
  have hcop : IsCoprime ((r ^ N : ℕ) : ℤ) ((p ^ m : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hrp))
  have hc1 : ζ ^ c = 1 := (hζ.zpow_eq_one_iff_dvd _).mpr (hcop.dvd_of_dvd_mul_right hd)
  rw [hc, hc1, one_mul]

theorem eq_of_isProPrimeElement_of_same_root_action {p : ℕ} {ka : Type} [Field ka] [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) {r : ℕ}
    [Fact r.Prime] (hrp : r ≠ p) {W : ValuationSubring A} (hW : W ≠ ⊤) {τ : GaloisClosureAutGroup E A} {t : E}
    {s ζ : ℕ → A} (hτI : IsInertiaElement τ W) (hτR : IsProPrimeElement r τ) (hK : IsUniformizerKummerDatum E A r W τ t s ζ)
    {y1 y2 : GaloisClosureAutGroup E A} (hI1 : IsInertiaElement y1 W) (hI2 : IsInertiaElement y2 W)
    (hR : IsProPrimeElement r (y1 * y2⁻¹))
    (hsame : ∀ N, ∃ a : ℤ, y1 (s N) = ζ N ^ a * s N ∧ y2 (s N) = ζ N ^ a * s N) : y1 = y2 := by
  have hr : r.Prime := Fact.out
  have hx := kill hS hrp hW hτI hτR hK (inert_mul hI1 (inert_inv hI2)) hR (fun N => by
    obtain ⟨a, h1, h2⟩ := hsame N
    have hprim := (hK.2.2 N).2.1
    have hζ0 : ζ N ≠ 0 := hprim.ne_zero (pow_ne_zero _ hr.ne_zero)
    have h3 := act_inv (fix_root hS hr hrp hI2 N hprim.pow_eq_one) hζ0 h2
    rw [act_mul (fix_root hS hr hrp hI1 N hprim.pow_eq_one) h1 h3 hζ0, add_neg_cancel,
      zpow_zero, one_mul])
  exact mul_inv_eq_one.mp hx

variable [Algebra.IsAlgebraic E A]

theorem tau_inert {r : ℕ} (hr : r.Prime) {σ : GaloisClosureAutGroup E A} {W : ValuationSubring A}
    (hσ : IsInertiaElement σ W) : IsInertiaElement (ProPartAut hr σ) W := by
  refine ⟨?_, ?_⟩
  · rw [fixesValuationSubring_iff]
    intro a
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hr σ h1 h2 le_rfl]
    exact fixesValuationSubring_iff.mp (fixesValuationSubring_pow hσ.1 _) a
  · intro a ha
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hr σ h1 h2 le_rfl]
    exact (isInertiaElement_pow hσ _).2 a ha

theorem isProPrimeElement_proPartAut₂ {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) : IsProPrimeElement r (ProPartAut hr σ) := by
  intro a
  obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
  refine ⟨LeastAutPeriod σ a, ?_⟩
  rw [proPartAut_pow hr σ h1 h2 le_rfl]
  obtain ⟨k, hk⟩ := dvd_proPartExponent_mul_pow hr h1 (le_refl (LeastAutPeriod σ a))
  rw [hk, closureAut_pow_mul_apply_eq_self σ h2 k]

theorem tau_comm {r : ℕ} (hr : r.Prime) {σ g : GaloisClosureAutGroup E A} (hg : Commute g σ) :
    Commute g (ProPartAut hr σ) := by
  ext a
  show g (ProPartAut hr σ a) = ProPartAut hr σ (g a)
  obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
  have hpa : ∀ n : ℕ, g ((σ ^ n) a) = (σ ^ n) (g a) := fun n =>
    congrArg (fun f : GaloisClosureAutGroup E A => f a) (hg.pow_right n).eq
  have h2' : (σ ^ LeastAutPeriod σ a) (g a) = g a := by rw [← hpa, h2]
  rw [proPartAut_apply hr σ h1 h2 le_rfl, proPartAut_apply hr σ h1 h2' le_rfl, hpa]

theorem tau_act {r : ℕ} (hr : r.Prime) {σ : GaloisClosureAutGroup E A} {s ζ : A} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ (r ^ N)) (hz : σ ζ = ζ) {k : ℤ} (hk : σ s = ζ ^ k * s) :
    ProPartAut hr σ s = ζ ^ k * s := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hr.ne_zero)
  obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ s
  rw [proPartAut_apply hr σ h1 h2 (le_max_left _ N), act_pow hz hζ0 hk]
  set e := ProPartExponent hr (max (LeastAutPeriod σ s) N)
  have hm : ((r ^ N : ℕ) : ℤ) ∣ 1 - (e : ℤ) := by
    have := (proPartExponent_modEq_one hr (le_max_right (LeastAutPeriod σ s) N)).dvd
    exact_mod_cast this
  have h1' : ζ ^ (k * (1 - (e : ℤ))) = 1 :=
    (hζ.zpow_eq_one_iff_dvd _).mpr (Dvd.dvd.mul_left hm k)
  congr 1
  calc ζ ^ (k * (e : ℤ)) = ζ ^ (k * (e : ℤ)) * ζ ^ (k * (1 - (e : ℤ))) := by rw [h1', mul_one]
    _ = ζ ^ k := by rw [← zpow_add₀ hζ0]; congr 1; ring

end InertiaProPrimePart
end G
end PadicSections
