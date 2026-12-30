import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.Statements

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem charP_of_isFiniteFunctionFieldSetting (hS : IsFiniteFunctionFieldSetting p ka E A) : CharP A p := by
  obtain ⟨hp, -, hc, -, hA⟩ := hS
  have := hc
  have hinj : Function.Injective ((algebraMap E A).comp (algebraMap ka E)) :=
    (algebraMap E A).injective.comp (algebraMap ka E).injective
  exact charP_of_injective_ringHom hinj p

theorem natCast_prime_pow_ne_zero_of_functionFieldSetting (hS : IsFiniteFunctionFieldSetting p ka E A) {r : ℕ} (hr : r.Prime) (hrp : r ≠ p)
    (c : ℕ) : ((r ^ c : ℕ) : A) ≠ 0 := by
  have := charP_of_isFiniteFunctionFieldSetting hS
  rw [Ne, CharP.cast_eq_zero_iff A p]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hS.1 hr).mp (hS.1.dvd_of_dvd_pow h)
  exact hrp this.symm

theorem exists_isPrimitiveRoot_prime_pow_of_functionFieldSetting (hS : IsFiniteFunctionFieldSetting p ka E A) {r : ℕ} (hr : r.Prime) (hrp : r ≠ p) (c : ℕ) :
    ∃ ζ : A, IsPrimitiveRoot ζ (r ^ c) := by
  have : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  have : NeZero ((r ^ c : ℕ) : A) := ⟨natCast_prime_pow_ne_zero_of_functionFieldSetting hS hr hrp c⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot A (r ^ c)

theorem exists_pow_eq_of_functionFieldSetting (hS : IsFiniteFunctionFieldSetting p ka E A) (n : ℕ) (hn : n ≠ 0) (g : A) :
    ∃ α : A, α ^ n = g := by
  have : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  exact IsAlgClosed.exists_pow_nat_eq g (Nat.pos_of_ne_zero hn)

theorem isFrobeniusPeriodicConstant_of_root_of_unity (hS : IsFiniteFunctionFieldSetting p ka E A) {r : ℕ} (hr : r.Prime) (hrp : r ≠ p)
    (c : ℕ) (z : A) (hz : z ^ (r ^ c) = 1) : IsFrobeniusPeriodicConstant p A z := by
  have hcop : Nat.Coprime p (r ^ c) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hS.1 hr).mpr hrp.symm)
  refine ⟨Nat.totient (r ^ c), Nat.totient_pos.mpr (pow_pos hr.pos c), ?_⟩
  have hm : p ^ Nat.totient (r ^ c) % (r ^ c) = 1 % (r ^ c) := Nat.ModEq.pow_totient hcop
  have key : ∀ m : ℕ, z ^ m = z ^ (m % (r ^ c)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m (r ^ c), pow_add, pow_mul, hz, one_pow, one_mul]
  rw [key, hm, ← key, pow_one]

theorem valuation_eq_one_of_pow_eq_one₆ {W : ValuationSubring A} (a : A) (ha : a ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (h : W.valuation a ^ m = 1) : W.valuation a = 1 := by
  have h0 : W.valuation a ≠ 0 := by simpa using ha
  rcases lt_trichotomy (W.valuation a) 1 with hl | he | hg
  · exfalso
    have : W.valuation a ^ m < 1 := pow_lt_one₀ zero_le' hl (by omega)
    rw [h] at this
    exact lt_irrefl _ this
  · exact he
  · exfalso
    have : 1 < W.valuation a ^ m := one_lt_pow₀ hg (by omega)
    rw [h] at this
    exact lt_irrefl _ this

theorem valuation_eq_one_of_isFrobeniusPeriodicConstant {W : ValuationSubring A} (a : A) (ha : a ≠ 0) (hc : IsFrobeniusPeriodicConstant p A a)
    (hp : 1 < p) : W.valuation a = 1 := by
  obtain ⟨n, hn, he⟩ := hc
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp
  have h0 : W.valuation a ≠ 0 := by simpa using ha
  apply valuation_eq_one_of_pow_eq_one₆ a ha (p ^ n - 1) (by omega)
  have h2 : W.valuation a ^ (p ^ n - 1) * W.valuation a = 1 * W.valuation a := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← map_pow, he, one_mul]
  exact mul_right_cancel₀ h0 h2

end G
end PadicSections
