import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveExtension
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_norm
open LocalCorrespondence LocalCorrespondence.LF

theorem imDegF {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hx : 2 ≤ x.q) {f : ℕ} (hq : y.q = x.q ^ f) {w' : y.W} {w : x.W}
    (hi : e.Im w' w) : deg w = f * deg w' := by
  have := ArtinGaloisProofs.e_e53.charZeroK x
  have : CharZero x.Kb := charZero_of_injective_algebraMap (algebraMap x.K x.Kb).injective
  set D := deg w - f * deg w' with hD
  set m := D.natAbs + 2 with hm
  have hN : 0 < x.q ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  have : NeZero (x.q ^ m - 1) := ⟨hN.ne'⟩
  have : NeZero ((x.q ^ m - 1 : ℕ) : x.Kb) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
  have hz : ζ ^ x.q ^ m = ζ := by
    rw [show x.q ^ m = x.q ^ m - 1 + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  have hz' : e.b ζ ^ y.q ^ m = e.b ζ := by
    rw [← map_pow, hq, ← pow_mul]
    congr 1
    simpa [mul_comm] using ArtinGaloisProofs.e_e53.per hz 0 f
  have hm0 : (0 : ℤ) < m := by omega
  set k := (deg w % m).toNat with hkdef
  have hk : (k : ℤ) = deg w % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  set k' := (deg w' % m).toNat with hk'def
  have hk' : (k' : ℤ) = deg w' % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h1 := hi ζ
  rw [ArtinGaloisProofs.e_e53.act w ζ m (by omega) hz k (by rw [hk, Int.emod_def]; simp),
    ArtinGaloisProofs.e_e53.act w' (e.b ζ) m (by omega) hz' k' (by rw [hk', Int.emod_def]; simp), hq, ← pow_mul, ← map_pow,
    e.b.injective.eq_iff] at h1
  set k'' := (f * k') % m with hk''def
  have h2 : ζ ^ x.q ^ (f * k') = ζ ^ x.q ^ k'' :=
    ArtinGaloisProofs.e_e53.per_eq hz (by rw [hk''def]; push_cast; exact (Int.mod_modEq _ _).dvd)
  rw [h2] at h1
  have hlt : ∀ j, j < m → x.q ^ j < x.q ^ m - 1 := fun j hj => by
    have a : x.q ^ j ≤ x.q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have b : x.q ^ m = x.q * x.q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have c : x.q ≤ x.q ^ (m - 1) := Nat.le_self_pow (by omega) _
    have : 2 * x.q ^ (m - 1) ≤ x.q * x.q ^ (m - 1) := Nat.mul_le_mul_right _ hx
    omega
  have hkm : k < m := by have := Int.emod_lt_of_pos (deg w) hm0; omega
  have hkm'' : k'' < m := Nat.mod_lt _ (by omega)
  have e3 := hζ.pow_inj (hlt k hkm) (hlt k'' hkm'') h1
  have e4 : k = k'' := Nat.pow_right_injective hx e3
  have hdv : (m : ℤ) ∣ D := by
    have a1 : (k : ℤ) ≡ deg w [ZMOD m] := by rw [hk]; exact Int.mod_modEq _ _
    have a2 : (k' : ℤ) ≡ deg w' [ZMOD m] := by rw [hk']; exact Int.mod_modEq _ _
    have a3 : (k'' : ℤ) ≡ f * k' [ZMOD m] := by rw [hk''def]; push_cast; exact Int.mod_modEq _ _
    have a4 : deg w ≡ f * deg w' [ZMOD m] :=
      a1.symm.trans ((congrArg (fun t : ℕ => (t : ℤ)) e4 ▸ a3).trans (a2.mul_left _))
    exact Int.ModEq.dvd a4.symm
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (by rw [Int.natAbs_natCast]; omega)
  omega

end ArtinGaloisProofs.e_norm
