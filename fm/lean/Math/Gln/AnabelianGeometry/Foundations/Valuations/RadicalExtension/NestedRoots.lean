import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem isFrobeniusPeriodicConstant_of_pow_eq_one {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N) {ζ : A}
    (hζ : ζ ^ N = 1) : IsFrobeniusPeriodicConstant p A ζ := by
  refine ⟨Nat.totient N, Nat.totient_pos.mpr (by omega), ?_⟩
  have hmod : p ^ Nat.totient N ≡ 1 [MOD N] :=
    Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  rw [← Nat.div_add_mod (p ^ Nat.totient N) N, pow_add, pow_mul, hζ, one_pow, one_mul,
    show p ^ Nat.totient N % N = 1 % N from hmod]
  rcases Nat.lt_or_ge 1 N with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have : N = 1 := by omega
    subst this
    rw [pow_one] at hζ
    rw [hζ, one_pow]

theorem root_mem_adjoin_nested_root {p : ℕ} (hp : p.Prime) (F : IntermediateField E A)
    (hF : ∀ a : A, IsFrobeniusPeriodicConstant p A a → a ∈ F) {t z w : A} {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hpN : ¬ p ∣ N) (hz : z ^ N = t) (hw : w ^ (N * M) = t) :
    z ∈ IntermediateField.adjoin F {w} := by
  by_cases hw0 : w = 0
  · have ht : t = 0 := by rw [← hw, hw0, zero_pow (by positivity)]
    have : z = 0 := pow_eq_zero_iff (by omega) |>.mp (hz.trans ht)
    rw [this]; exact zero_mem _
  · have ht0 : t ≠ 0 := by rw [← hw]; exact pow_ne_zero _ hw0
    set ζ := z / w ^ M with hζdef
    have hζ : ζ ^ N = 1 := by
      rw [hζdef, div_pow, hz, ← pow_mul, mul_comm M N, hw, div_self ht0]
    have hζF : ζ ∈ F := hF ζ (isFrobeniusPeriodicConstant_of_pow_eq_one hp hN hpN hζ)
    have hzeq : z = ζ * w ^ M := by
      rw [hζdef, div_mul_cancel₀ _ (pow_ne_zero _ hw0)]
    rw [hzeq]
    refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self F w) _)
    exact IntermediateField.algebraMap_mem _ (⟨ζ, hζF⟩ : F)

end G
end PadicSections
