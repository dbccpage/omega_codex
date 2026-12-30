import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Basic

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem eps_pow_add {ε : ℕ → CC} (h : isCompatibleRootsOfUnity p ε) (m j : ℕ) :
    ε (m + j) ^ (p ^ j) = ε m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, h.2.2 (m + j), ih]

theorem isCompatibleRootsOfUnity_pow_eq_one {ε : ℕ → CC} (h : isCompatibleRootsOfUnity p ε) (n : ℕ) : ε n ^ (p ^ n) = 1 := by
  have := eps_pow_add h 0 n
  rw [Nat.zero_add, h.1] at this
  exact this

theorem isCompatibleRootsOfUnity_isPrimitiveRoot {ε : ℕ → CC} (h : isCompatibleRootsOfUnity p ε) (n : ℕ) :
    IsPrimitiveRoot (ε n) (p ^ n) := by
  have hp := (Fact.out : p.Prime)
  have hd : orderOf (ε n) ∣ p ^ n := orderOf_dvd_of_pow_eq_one (isCompatibleRootsOfUnity_pow_eq_one h n)
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).1 hd
  rcases n with _ | n
  · simp only [pow_zero]
    have : ε 0 = 1 := h.1
    rw [this]; exact IsPrimitiveRoot.one
  · have hkn : k = n + 1 := by
      by_contra hne
      have hle : k ≤ n := by omega
      have h1 : ε (n + 1) ^ (p ^ n) = 1 := by
        have : orderOf (ε (n + 1)) ∣ p ^ n := by
          rw [hk']; exact Nat.pow_dvd_pow p hle
        exact orderOf_dvd_iff_pow_eq_one.1 this
      have h2 := eps_pow_add h 1 n
      rw [Nat.add_comm 1 n] at h2
      rw [h2] at h1
      exact h.2.1 h1
    rw [show p ^ (n + 1) = orderOf (ε (n + 1)) by rw [hk', hkn]]
    exact IsPrimitiveRoot.orderOf (ε (n + 1))

theorem constants_mem_FF (S : gaussFieldSetting p CC) : ∀ a ∈ S.C', a ∈ S.FF := by
  intro a ha
  have h0 : a ∈ (S.FF0 : Set CC) := by
    rw [S.FF0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ha))
  rw [S.FF_eq]
  exact Subfield.subset_closure (Or.inl h0)

theorem gaussVariable_mem_FF (S : gaussFieldSetting p CC) (i : Fin S.g) : S.y i ∈ S.FF := by
  have h0 : S.y i ∈ (S.FF0 : Set CC) := by
    rw [S.FF0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  rw [S.FF_eq]
  exact Subfield.subset_closure (Or.inl h0)

theorem eps_mem_C' [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    (h : isCompatibleRootsOfUnity p ε) (n : ℕ) : ε n ∈ S.C' := by
  have := S.C'_algClosed
  have : CharZero S.C' := RingHom.charZero S.C'.subtype
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hN.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ n) S.C')
    (Polynomial.degree_cyclotomic_pos (p ^ n) S.C' hN).ne'
  have hzp : IsPrimitiveRoot z (p ^ n) := Polynomial.isRoot_cyclotomic_iff.mp hz
  have hzc : IsPrimitiveRoot (S.C'.subtype z) (p ^ n) :=
    hzp.map_of_injective Subtype.val_injective
  obtain ⟨i, -, hi⟩ := hzc.eq_pow_of_pow_eq_one (isCompatibleRootsOfUnity_pow_eq_one h n)
  rw [← hi]
  exact S.C'.pow_mem z.2 i

theorem isometricAutFixing_fix_eps [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    (h : isCompatibleRootsOfUnity p ε) (σ : isometricAutFixing S.FF) (n : ℕ) : σ.1 (ε n) = ε n :=
  isometricAutFixing_fix σ (constants_mem_FF S _ (eps_mem_C' S h n))

theorem kummer_add [CharZero CC] (S : gaussFieldSetting p CC) {ε r : ℕ → CC}
    {κ : isometricAutFixing S.FF → ℤ_[p]} (hε : isCompatibleRootsOfUnity p ε) (hr : ∀ n, r n ≠ 0)
    (hκ : isKummerMap S.FF ε r κ) (σ τ : isometricAutFixing S.FF) : κ (σ * τ) = κ σ + κ τ := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  have h1 := hκ (σ * τ) n
  rw [isometricAutFixing_mul_apply, hκ τ n, map_mul, map_pow, isometricAutFixing_fix_eps S hε σ n, hκ σ n] at h1
  have h2 : ε n ^ (PadicInt.toZModPow n (κ (σ * τ))).val =
      ε n ^ ((PadicInt.toZModPow n (κ τ)).val + (PadicInt.toZModPow n (κ σ)).val) := by
    rw [pow_add]
    apply mul_right_cancel₀ (hr n)
    rw [← h1]
    ring
  have hfo : IsOfFinOrder (ε n) := isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, hp, isCompatibleRootsOfUnity_pow_eq_one hε n⟩
  have h3 := hfo.pow_eq_pow_iff_modEq.1 h2
  rw [← (isCompatibleRootsOfUnity_isPrimitiveRoot hε n).eq_orderOf] at h3
  rw [map_add]
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
  simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h4
  rw [h4, add_comm]

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
