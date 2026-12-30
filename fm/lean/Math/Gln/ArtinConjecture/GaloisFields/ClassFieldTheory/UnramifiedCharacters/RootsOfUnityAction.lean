import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.xiExt
open LocalCorrespondence

theorem pow_iter {R : Type} [Monoid R] (ζ : R) (q m : ℕ) (h : ζ ^ q ^ m = ζ) (c n : ℕ) :
    ζ ^ q ^ (m * c + n) = ζ ^ q ^ n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show m * (c + 1) + n = m + (m * c + n) by ring, pow_add, pow_mul, h, ih]

theorem pow_modEq {R : Type} [Monoid R] (ζ : R) (q m : ℕ) (h : ζ ^ q ^ m = ζ) (a b : ℕ)
    (hab : (a : ℤ) ≡ b [ZMOD m]) : ζ ^ q ^ a = ζ ^ q ^ b := by
  have h' : a % m = b % m := by
    have := hab; unfold Int.ModEq at this; exact_mod_cast this
  rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, pow_iter ζ q m h, pow_iter ζ q m h, h']

theorem pow_root {R : Type} [Monoid R] (ζ : R) (q m N : ℕ) (h : ζ ^ q ^ m = ζ) :
    (ζ ^ N) ^ q ^ m = ζ ^ N := by
  rw [← pow_mul, mul_comm, pow_mul, h]

theorem toNat_emod (k : ℤ) (m : ℕ) (hm : 0 < m) : (((k % m).toNat : ℕ) : ℤ) ≡ k [ZMOD m] := by
  have h0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by exact_mod_cast hm.ne')
  rw [Int.toNat_of_nonneg h0]
  exact Int.mod_modEq k m

def Act (x : LF) (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) : Prop :=
  ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → ∀ n : ℕ, (n : ℤ) ≡ Multiplicative.toAdd w.2 [ZMOD m] →
    w.1 ζ = ζ ^ x.q ^ n

theorem act_of_mem (x : LF) (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) (hw : w ∈ x.W) : Act x w := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨h2, h1⟩ := hw
    intro ζ m hm hζ n hn
    rw [h1 ζ m hm hζ]
    rw [h2, toAdd_ofAdd] at hn
    have := pow_modEq ζ x.q m hζ 1 n (by exact_mod_cast hn.symm)
    rw [pow_one] at this
    exact this
  | one =>
    intro ζ m hm hζ n hn
    rw [Prod.fst_one, AlgEquiv.one_apply]
    rw [Prod.snd_one, toAdd_one] at hn
    have := pow_modEq ζ x.q m hζ n 0 (by exact_mod_cast hn)
    rw [this, pow_zero, pow_one]
  | mul a b _ _ ha hb =>
    intro ζ m hm hζ n hn
    rw [Prod.fst_mul, AlgEquiv.mul_apply]
    rw [Prod.snd_mul, toAdd_mul] at hn
    have hb' := hb ζ m hm hζ _ (toNat_emod (Multiplicative.toAdd b.2) m hm)
    have ha' := ha ζ m hm hζ _ (toNat_emod (Multiplicative.toAdd a.2) m hm)
    rw [hb', map_pow, ha', ← pow_mul, ← pow_add]
    apply pow_modEq ζ x.q m hζ
    push_cast
    exact ((toNat_emod _ m hm).add (toNat_emod _ m hm)).trans hn.symm
  | inv a _ ha =>
    intro ζ m hm hζ n hn
    rw [Prod.fst_inv, Prod.snd_inv, toAdd_inv] at *
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, map_pow,
      ha ζ m hm hζ _ (toNat_emod (Multiplicative.toAdd a.2) m hm), ← pow_mul, ← pow_add]
    have := pow_modEq ζ x.q m hζ (((Multiplicative.toAdd a.2) % m).toNat + n) 0 (by
      push_cast
      have h1 := toNat_emod (Multiplicative.toAdd a.2) m hm
      have h2 := h1.add hn
      simpa using h2)
    rw [this, pow_zero, pow_one]

end ArtinGaloisProofs.xiExt
