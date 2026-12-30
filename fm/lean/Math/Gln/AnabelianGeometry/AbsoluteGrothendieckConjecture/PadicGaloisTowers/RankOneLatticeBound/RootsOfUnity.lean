import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPrimitiveRoot_of_pow_prime_eq {ξ ζ : ℂ_[p]} {j : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (j + 1)))
    (hξ : ξ ^ p = ζ) : IsPrimitiveRoot ξ (p ^ (j + 2)) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have h1 : ξ ^ (p ^ (j + 2)) = 1 := by
    rw [pow_succ', pow_mul, hξ, hζ.pow_eq_one]
  have hdvd : orderOf ξ ∣ p ^ (j + 2) := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨a, ha, hoa⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  have hord : orderOf (ξ ^ p) = p ^ (j + 1) := by rw [hξ]; exact hζ.eq_orderOf.symm
  rw [orderOf_pow' ξ hp0, hoa] at hord
  rcases a with _ | a
  · simp at hord
    have : 1 < p ^ (j + 1) := Nat.one_lt_pow (by omega) hp.out.one_lt
    omega
  · have hg : Nat.gcd (p ^ (a + 1)) p = p := by
      rw [Nat.gcd_eq_right (dvd_pow_self p (by omega))]
    rw [hg, pow_succ, Nat.mul_div_cancel _ hp.out.pos] at hord
    have := Nat.pow_right_injective hp.out.two_le hord
    rw [this] at hoa
    rw [show j + 2 = j + 1 + 1 by omega, ← hoa]
    exact IsPrimitiveRoot.orderOf ξ

def compatibleRootSystem : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose
  | (j + 2) => (IsAlgClosed.exists_pow_nat_eq (compatibleRootSystem (j + 1)) hp.out.pos).choose

theorem compatibleRootSystem_pow (j : ℕ) : compatibleRootSystem (p := p) (j + 1) ^ p = compatibleRootSystem j := by
  rcases j with _ | j
  · exact (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose_spec.pow_eq_one
  · exact (IsAlgClosed.exists_pow_nat_eq (compatibleRootSystem (p := p) (j + 1)) hp.out.pos).choose_spec

theorem compatibleRootSystem_prim (j : ℕ) : IsPrimitiveRoot (compatibleRootSystem (p := p) j) (p ^ j) := by
  induction j with
  | zero => simp [compatibleRootSystem]
  | succ j ih =>
    rcases j with _ | j
    · simpa [compatibleRootSystem] using (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose_spec
    · exact isPrimitiveRoot_of_pow_prime_eq ih (compatibleRootSystem_pow (j + 1))

theorem exists_compatible_roots_of_unity : compatibleRootsOfUnityExist₂ p :=
  ⟨compatibleRootSystem, compatibleRootSystem_prim, compatibleRootSystem_pow⟩

theorem fixesRootOfUnityIff_holds : fixesRootOfUnityIff p := by
  intro m ζ hζ σ
  rw [inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one σ, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  constructor
  · intro h
    have hfo : IsOfFinOrder ζ :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos hp.out.pos m, hζ.pow_eq_one⟩
    have h2 := hfo.pow_eq_pow_iff_modEq.1 (h.trans (pow_one ζ).symm)
    rw [← hζ.eq_orderOf] at h2
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_one] at h2
    exact h2
  · intro h
    rw [h]
    rcases m with _ | m
    · rw [pow_zero] at hζ
      rw [IsPrimitiveRoot.one_right_iff.1 hζ, one_pow]
    · have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
      rw [ZMod.val_one, pow_one]

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
