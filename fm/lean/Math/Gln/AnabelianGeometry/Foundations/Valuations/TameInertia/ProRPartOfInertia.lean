import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPart
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FixesRootsOfUnity
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatementsPrime

namespace PadicSections
namespace G

theorem isInertiaElement_pow {E A : Type} [Field E] [Field A] [Algebra E A] {σ : GaloisClosureAutGroup E A}
    {W : ValuationSubring A} (hσ : IsInertiaElement σ W) : ∀ k : ℕ, IsInertiaElement (σ ^ k) W := by
  intro k
  refine ⟨fixesValuationSubring_pow hσ.1 k, ?_⟩
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    have hk : (σ ^ k) a ∈ W := (fixesValuationSubring_iff.mp (fixesValuationSubring_pow hσ.1 k) a).mpr ha
    have e : (σ ^ (k + 1)) a - a = (σ ((σ ^ k) a) - (σ ^ k) a) + ((σ ^ k) a - a) := by
      rw [pow_succ', AlgEquiv.mul_apply]; ring
    rw [e]
    exact Valuation.map_add_lt _ (hσ.2 _ hk) (ih a ha)

theorem pow_eq_pow_mod_of_pow_eq_one₇ {M : Type} [Monoid M] {z : M} {m : ℕ} (hm : z ^ m = 1) (x : ℕ) :
    z ^ x = z ^ (x % m) := by
  conv_lhs => rw [← Nat.mod_add_div x m, pow_add, pow_mul, hm, one_pow, mul_one]

theorem proPartKeepsRootActionOfPrime_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) : ProPartKeepsRootActionOfPrime p ka E A r := by
  intro hr hS hrp W hW σ t s ζ hσ hsN
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  refine ⟨ProPartAut hr σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fixesValuationSubring_iff]
    intro a
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hr σ h1 h2 le_rfl]
    exact fixesValuationSubring_iff.mp (fixesValuationSubring_pow hσ.1 _) a
  · intro a ha
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hr σ h1 h2 le_rfl]
    exact (isInertiaElement_pow hσ _).2 a ha
  · intro a
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    refine ⟨LeastAutPeriod σ a, ?_⟩
    rw [proPartAut_pow hr σ h1 h2 le_rfl]
    obtain ⟨k, hk⟩ := dvd_proPartExponent_mul_pow hr h1 (le_refl (LeastAutPeriod σ a))
    rw [hk, closureAut_pow_mul_apply_eq_self σ h2 k]
  · intro N
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ (s N)
    rw [proPartAut_apply hr σ h1 h2 (le_max_left _ N)]
    have hz : σ (ζ N) = ζ N := inert_fix_root hσ (pow_ne_zero _ hr.ne_zero)
      (valuation_natCast_prime_pow_eq_one W hr hrp N) (hsN N).2.1.pow_eq_one
    have hp : ∀ j : ℕ, (σ ^ j) (s N) = ζ N ^ j * s N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hz, (hsN N).2.2, pow_succ]
        ring
    rw [hp]
    congr 1
    have hm := (hsN N).2.1.pow_eq_one
    rw [pow_eq_pow_mod_of_pow_eq_one₇ hm, proPartExponent_modEq_one hr (le_max_right (LeastAutPeriod σ (s N)) N),
      ← pow_eq_pow_mod_of_pow_eq_one₇ hm, pow_one]

end G
end PadicSections
