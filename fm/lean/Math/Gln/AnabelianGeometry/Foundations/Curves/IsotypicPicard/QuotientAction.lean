import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.KummerRootDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_not_dvd_mul_modEq_prime_pow {l p s a : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p) (hs : 1 ≤ s) (ha : ¬ l ∣ a) :
    ∃ a' : ℕ, ¬ l ∣ a' ∧ a' * p ≡ a [MOD l ^ s] := by
  have hcop : Nat.Coprime p (l ^ s) := Nat.Coprime.pow_right s ((Nat.coprime_primes hp hl).mpr hlp.symm)
  have h1 : 1 < l ^ s := Nat.one_lt_pow (by omega) hl.one_lt
  have ht : 0 < Nat.totient (l ^ s) := Nat.totient_pos.mpr (by omega)
  set m := p ^ (Nat.totient (l ^ s) - 1) with hmdef
  have hpm : p * m ≡ 1 [MOD l ^ s] := by
    have he := Nat.ModEq.pow_totient hcop
    rwa [hmdef, ← pow_succ', Nat.sub_add_cancel ht]
  have hmod : a * m * p ≡ a [MOD l ^ s] := by
    have := Nat.ModEq.mul_left a hpm
    rw [mul_one] at this
    calc a * m * p = a * (p * m) := by ring
      _ ≡ a [MOD l ^ s] := this
  refine ⟨a * m, ?_, hmod⟩
  intro hdiv
  apply ha
  have hls : l ∣ l ^ s := dvd_pow_self l (by omega)
  have h2 : a * m * p ≡ a [MOD l] := Nat.ModEq.of_dvd hls hmod
  have h3 : l ∣ a * m * p := Dvd.dvd.mul_right hdiv p
  exact (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h3)))

theorem pow_pow_eq_pow_of_modEq_orderOf {G : Type} [Group G] (x : G) {s a a' p l : ℕ} (ho : orderOf x = l ^ s)
    (h : a' * p ≡ a [MOD l ^ s]) : (x ^ a') ^ p = x ^ a := by
  rw [← pow_mul]
  exact (pow_eq_pow_iff_modEq).mpr (ho ▸ h)

section A

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem exists_quotient_levelAction (𝒯 : T2 K k) (hρ' : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ' g (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T' (𝒯.d g c))
    (N : Subgroup 𝒯.Pg) (hN : N.Normal) (hfx : (fx k 𝒯.ρ' N : Set 𝒯.T') = Fxd 𝒯.ρ' N) {Q : Type} [Group Q]
    (q : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* Q) (hq : Function.Surjective q)
    (hker : ∀ g, q g = 1 ↔ (g : 𝒯.Pg) ∈ N) :
    ∃ σ : Q →* (fx k 𝒯.ρ' N ≃ₐ[k] fx k 𝒯.ρ' N), ∀ g z, ((σ (q g) z : fx k 𝒯.ρ' N) : 𝒯.T') = 𝒯.ρ' g z := by
  have hkl : q.ker ≤ (normalLevelRestrictionHom 𝒯 hρ' N hN hfx).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    have hgN := (hker g).mp hg
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    rw [normalLevelRestrictionHom_apply, AlgEquiv.one_apply]
    have hz : (z : 𝒯.T') ∈ Fxd 𝒯.ρ' N := by rw [← hfx]; exact z.2
    exact hz g hgN
  refine ⟨(q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)) ⟨_, hkl⟩, ?_⟩
  intro g z
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

end A

end PadicSections.G.Mv
