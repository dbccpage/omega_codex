import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.RootsOfUnityAction
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.xiExt
open LocalCorrespondence

theorem pow_lt_sub (Q m n : ℕ) (hQ : 2 ≤ Q) (hm : 2 ≤ m) (hn : n < m) : Q ^ n < Q ^ m - 1 := by
  have h1 : Q ^ n ≤ Q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Q ^ m = Q * Q ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : 2 ≤ Q ^ (m - 1) := by
    calc 2 ≤ Q := hQ
    _ = Q ^ 1 := (pow_one Q).symm
    _ ≤ Q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 * Q ^ (m - 1) ≤ Q ^ m := by rw [h2]; exact Nat.mul_le_mul_right _ hQ
  generalize Q ^ n = a at *
  generalize Q ^ (m - 1) = b at *
  generalize Q ^ m = c at *
  omega

theorem deg_im (x y : LF) (e : Ext x y) (f : ℕ) (hq : y.q = x.q ^ f) (hQ : 2 ≤ x.q)
    (g' : y.W) (g : x.W) (h : e.Im g' g) : LF.deg g = f * LF.deg g' := by
  have key : ∀ m : ℕ, 2 ≤ m → (m : ℤ) ∣ LF.deg g - f * LF.deg g' := by
    intro m hm
    have hm0 : 0 < m := by omega
    have hpos : 0 < x.q ^ m - 1 := by
      have := pow_lt_sub x.q m 0 hQ hm hm0
      omega
    have hne : ((x.q ^ m - 1 : ℕ) : x.Kb) ≠ 0 := by
      rw [← map_natCast ((algebraMap x.K x.Kb).comp (algebraMap x.F x.K))]
      exact ((RingHom.injective _).ne_iff' (map_zero _)).mpr (Nat.cast_ne_zero.mpr hpos.ne')
    have : NeZero ((x.q ^ m - 1 : ℕ) : x.Kb) := ⟨hne⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
    have hζq : ζ ^ x.q ^ m = ζ := by
      have : x.q ^ m = (x.q ^ m - 1) + 1 := by omega
      rw [this, pow_succ, hζ.pow_eq_one, one_mul]
    have hg := act_of_mem x g.1 g.2 ζ m hm0 hζq _ (toNat_emod (LF.deg g) m hm0)
    have hζy : (e.b ζ) ^ y.q ^ m = e.b ζ := by
      rw [← map_pow, hq, ← pow_mul, show f * m = m * f + 0 by ring, pow_iter ζ x.q m hζq, pow_zero,
        pow_one]
    have hg' := act_of_mem y g'.1 g'.2 (e.b ζ) m hm0 hζy _ (toNat_emod (LF.deg g') m hm0)
    have him := h ζ
    rw [hg, hg', hq, ← pow_mul, ← map_pow] at him
    have hinj := e.b.injective him
    set n := (LF.deg g % m).toNat with hn
    set n' := (LF.deg g' % m).toNat with hn'
    have hr := pow_modEq ζ x.q m hζq (f * n') ((f * n') % m) (by
      push_cast
      exact (Int.mod_modEq _ _).symm)
    rw [hr] at hinj
    have hlt1 := pow_lt_sub x.q m n hQ hm (by
      have := Int.emod_lt_of_pos (LF.deg g) (by exact_mod_cast hm0 : (0 : ℤ) < m)
      omega)
    have hlt2 := pow_lt_sub x.q m ((f * n') % m) hQ hm (Nat.mod_lt _ hm0)
    have hpow : x.q ^ n = x.q ^ ((f * n') % m) := hζ.pow_inj hlt1 hlt2 hinj
    have hnr : n = (f * n') % m := Nat.pow_right_injective hQ hpow
    have h1 : (n : ℤ) ≡ LF.deg g [ZMOD m] := toNat_emod _ m hm0
    have h2 : (((f * n') % m : ℕ) : ℤ) ≡ f * LF.deg g' [ZMOD m] := by
      push_cast
      exact (Int.mod_modEq _ _).trans ((toNat_emod (LF.deg g') m hm0).mul_left _)
    rw [← hnr] at h2
    exact (h2.symm.trans h1).dvd
  have hz := key ((LF.deg g - f * LF.deg g').natAbs + 2) (by omega)
  have := Int.eq_zero_of_abs_lt_dvd hz (by push_cast; rw [Int.abs_eq_natAbs]; omega)
  omega

end ArtinGaloisProofs.xiExt
