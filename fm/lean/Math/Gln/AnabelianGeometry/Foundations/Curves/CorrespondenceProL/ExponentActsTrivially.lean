import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.TransferStatements

noncomputable section

namespace PadicSections
namespace G

theorem pow_eq_pow_mod_of_pow_eq_one₆ {M : Type} [Monoid M] (a : M) (m n : ℕ) (h : a ^ m = 1) : a ^ n = a ^ (n % m) := by
  conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, h, one_pow, one_mul]

theorem algEquiv_toEquiv_pow_apply {F0 A : Type} [Field F0] [Field A] [Algebra F0 A] (y : A ≃ₐ[F0] A) :
    ∀ (n : ℕ) (α : A), ((y.toEquiv : Equiv.Perm A) ^ n) α = (y ^ n) α := by
  intro n
  induction n with
  | zero => intro α; rfl
  | succ n ih =>
    intro α
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]
    rfl

theorem algEquiv_pow_apply_eq_of_fixed₂ {F0 A : Type} [Field F0] [Field A] [Algebra F0 A] (y : A ≃ₐ[F0] A) (z : A)
    (hz : y z = z) : ∀ n : ℕ, (y ^ n) z = z := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hz, ih]

theorem kummer_algEquiv_pow_apply_eq_pow_mul {F0 A : Type} [Field F0] [Field A] [Algebra F0 A] (y : A ≃ₐ[F0] A) (z v : A)
    (hz : y z = z) (hv : y v = z * v) : ∀ n : ℕ, (y ^ n) v = z ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hv, map_mul, ih, algEquiv_pow_apply_eq_of_fixed₂ y z hz n, pow_succ]
    ring

theorem exponentActsAsOne_holds : ExponentActsAsOne := by
  intro p l hp hl hpl F0 A _ _ _ y S hS a ha d Q e hd hQ hpQ he w hw
  classical
  obtain ⟨-, -, hemod⟩ := he
  have hPd : p ^ padicValNat p d.factorial ∣ d.factorial := pow_padicValNat_dvd
  have hn' : d.factorial * (Q - 1) / p ^ padicValNat p d.factorial =
      d.factorial / p ^ padicValNat p d.factorial * (Q - 1) := (Nat.div_mul_right_comm hPd _).symm
  have hmodn : e ≡ 1 [MOD d.factorial * (Q - 1) / p ^ padicValNat p d.factorial] := hemod
  have himg : S.image y = S := Finset.eq_of_subset_of_card_le
    (fun β hβ => by obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ; exact hS α hα)
    (by rw [Finset.card_image_of_injective _ y.injective])
  have hiff : ∀ α, α ∈ S ↔ (y.toEquiv : Equiv.Perm A) α ∈ S := by
    intro α
    constructor
    · exact hS α
    · intro h
      change y α ∈ S at h
      rw [← himg] at h
      obtain ⟨β, hβ, hβe⟩ := Finset.mem_image.mp h
      rw [← y.injective hβe]
      exact hβ
  set σ : Equiv.Perm S := Equiv.Perm.subtypePerm (y.toEquiv : Equiv.Perm A) (fun α => (hiff α).symm) with hσdef
  have hσpow : ∀ k (α : A) (hα : α ∈ S), ((σ ^ k) ⟨α, hα⟩ : A) = (y ^ k) α := by
    intro k α hα
    rw [hσdef, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply]
    exact algEquiv_toEquiv_pow_apply y k α
  have hσl : σ ^ (l ^ a) = 1 := by
    ext ⟨α, hα⟩
    rw [hσpow]
    exact ha α hα
  have ho1 : orderOf σ ∣ l ^ a := orderOf_dvd_of_pow_eq_one hσl
  have ho2 : orderOf σ ∣ d.factorial := (orderOf_dvd_card).trans (by
    rw [Fintype.card_perm, Fintype.card_coe]; exact Nat.factorial_dvd_factorial hd)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).mp ho1
  have hco : Nat.Coprime (orderOf σ) (p ^ padicValNat p d.factorial) := by
    rw [hj]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hp).mpr (Ne.symm hpl))
  have ho3 : orderOf σ ∣ d.factorial / p ^ padicValNat p d.factorial :=
    hco.dvd_of_dvd_mul_right (by rw [Nat.div_mul_cancel hPd]; exact ho2)
  have ho4 : orderOf σ ∣ d.factorial * (Q - 1) / p ^ padicValNat p d.factorial := by
    rw [hn']; exact Dvd.dvd.mul_right ho3 _
  have hσe : σ ^ e = σ := by
    rw [← pow_mod_orderOf, (Nat.ModEq.of_dvd ho4 hmodn : e % orderOf σ = 1 % orderOf σ),
      pow_mod_orderOf, pow_one]
  have hyeS : ∀ α ∈ S, (y ^ e) α = y α := by
    intro α hα
    have h1 := hσpow 1 α hα
    rw [pow_one, pow_one] at h1
    rw [← hσpow e α hα, hσe]
    exact h1
  refine ⟨fun α hα => by rw [hyeS α hα], fun α hα hfix => ?_⟩
  obtain ⟨ζ, hζ, hyζ, hyw⟩ := hw α hα hfix
  rw [kummer_algEquiv_pow_apply_eq_pow_mul y ζ (w α) hyζ hyw e, hyw]
  have hQ1 : (Q - 1) ∣ d.factorial * (Q - 1) / p ^ padicValNat p d.factorial := by
    rw [hn']; exact dvd_mul_left _ _
  have hm1 : e % (Q - 1) = 1 % (Q - 1) := Nat.ModEq.of_dvd hQ1 hmodn
  rw [pow_eq_pow_mod_of_pow_eq_one₆ ζ (Q - 1) e hζ, hm1, ← pow_eq_pow_mod_of_pow_eq_one₆ ζ (Q - 1) 1 hζ, pow_one]

end G
end PadicSections

end
