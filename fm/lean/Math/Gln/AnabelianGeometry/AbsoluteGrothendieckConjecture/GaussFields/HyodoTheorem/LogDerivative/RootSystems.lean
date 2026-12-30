import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem isCompatiblePowRoots_add_pow {a : CC} {r : ℕ → CC} (h : isCompatiblePowRoots p a r) (m j : ℕ) :
    r (m + j) ^ (p ^ j) = r m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, h.2 (m + j), ih]

theorem pow_mod_eq_of_pow_eq_one {x : CC} {N : ℕ} (hx : x ^ N = 1) (m : ℕ) :
    x ^ (m % N) = x ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hx, one_pow, one_mul]

theorem kummer_exists_aut_root_eq_rootOfUnity_pow_mul [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {a : CC} (ha : a ∈ S.FF) (ha0 : a ≠ 0) {r : ℕ → CC} (hr : isCompatiblePowRoots p a r)
    (σ : isometricAutFixing S.FF) (n : ℕ) : ∃ i < p ^ n, σ.1 (r n) = ε n ^ i * r n := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  have hrn := isCompatiblePowRoots_ne_zero hr ha0 n
  have hx : (σ.1 (r n) / r n) ^ (p ^ n) = 1 := by
    rw [div_pow, ← map_pow, compatiblePowRoots_pow_prime_pow hr n, isometricAutFixing_fix σ ha, div_self ha0]
  obtain ⟨i, hi, hie⟩ := (isCompatibleRootsOfUnity_isPrimitiveRoot hε n).eq_pow_of_pow_eq_one hx
  exact ⟨i, hi, by rw [hie, div_mul_cancel₀ _ hrn]⟩

theorem exists_isKummerMap_of_isCompatiblePowRoots [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    (hε : isCompatibleRootsOfUnity p ε) {a : CC} (ha : a ∈ S.FF) (ha0 : a ≠ 0) {r : ℕ → CC}
    (hr : isCompatiblePowRoots p a r) : ∃ κ : isometricAutFixing S.FF → ℤ_[p], isKummerMap S.FF ε r κ := by
  choose e he he' using fun σ n => kummer_exists_aut_root_eq_rootOfUnity_pow_mul S hε ha ha0 hr σ n
  have compat : ∀ σ k1 k2, k1 ≤ k2 →
      ((e σ k2 : ℕ) : ZMod (p ^ k1)) = ((e σ k1 : ℕ) : ZMod (p ^ k1)) := by
    intro σ k1 k2 hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : σ.1 (r k1) = ε k1 ^ e σ (k1 + j) * r k1 := by
      rw [← isCompatiblePowRoots_add_pow hr k1 j, map_pow, he' σ (k1 + j), mul_pow, ← pow_mul,
        mul_comm (e σ (k1 + j)), pow_mul, eps_pow_add hε k1 j]
    rw [he' σ k1] at h1
    have h2 := mul_right_cancel₀ (isCompatiblePowRoots_ne_zero hr ha0 k1) h1
    have hp : 0 < p ^ k1 := pow_pos (Fact.out : p.Prime).pos k1
    have hfo : IsOfFinOrder (ε k1) :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k1, hp, isCompatibleRootsOfUnity_pow_eq_one hε k1⟩
    have h3 := hfo.pow_eq_pow_iff_modEq.1 h2
    rw [← (isCompatibleRootsOfUnity_isPrimitiveRoot hε k1).eq_orderOf] at h3
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 h3).symm
  let f : isometricAutFixing S.FF → ∀ k : ℕ, Polynomial ℤ →+* ZMod (p ^ k) := fun σ k =>
    Polynomial.eval₂RingHom (Int.castRingHom _) ((e σ k : ℕ) : ZMod (p ^ k))
  have f_compat : ∀ σ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (f σ k2) = f σ k1 := by
    intro σ k1 k2 hk
    apply Polynomial.ringHom_ext
    · intro z; simp [f]
    · simp only [f, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ZMod.castHom_apply]
      rw [ZMod.cast_natCast (pow_dvd_pow p hk)]
      exact compat σ k1 k2 hk
  refine ⟨fun σ => PadicInt.lift (f_compat σ) Polynomial.X, fun σ n => ?_⟩
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  have h1 : PadicInt.toZModPow n (PadicInt.lift (f_compat σ) Polynomial.X) =
      ((e σ n : ℕ) : ZMod (p ^ n)) := by
    have := RingHom.congr_fun (PadicInt.lift_spec (f_compat σ) n) Polynomial.X
    rw [RingHom.comp_apply] at this
    rw [this]
    simp [f]
  rw [h1, ZMod.val_cast_of_lt (he σ n)]
  exact he' σ n

theorem isKummerMap_mul {K : Subfield CC} {ε r1 r2 : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {κ1 κ2 : isometricAutFixing K → ℤ_[p]} (h1 : isKummerMap K ε r1 κ1) (h2 : isKummerMap K ε r2 κ2) :
    isKummerMap K ε (fun n => r1 n * r2 n) (fun σ => κ1 σ + κ2 σ) := by
  intro σ n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  simp only [map_mul, h1 σ n, h2 σ n, map_add, ZMod.val_add,
    pow_mod_eq_of_pow_eq_one (isCompatibleRootsOfUnity_pow_eq_one hε n), pow_add]
  ring

theorem isKummerMap_unique {K : Subfield CC} {ε r : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    (hr : ∀ n, r n ≠ 0) {κ1 κ2 : isometricAutFixing K → ℤ_[p]} (h1 : isKummerMap K ε r κ1)
    (h2 : isKummerMap K ε r κ2) : κ1 = κ2 := by
  funext σ
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  have h := (h1 σ n).symm.trans (h2 σ n)
  have h' := mul_right_cancel₀ (hr n) h
  exact ZMod.val_injective _ ((isCompatibleRootsOfUnity_isPrimitiveRoot hε n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h')

theorem exists_isCompatiblePowRoots [IsAlgClosed CC] (a : CC) : ∃ r : ℕ → CC, isCompatiblePowRoots p a r := by
  choose g hg using fun b : CC => IsAlgClosed.exists_pow_nat_eq b (Fact.out : p.Prime).pos
  exact ⟨fun n => Nat.rec a (fun _ b => g b) n, rfl, fun n => hg _⟩

theorem isCompatiblePowRoots_div {a b : CC} {ra rb : ℕ → CC} (ha : isCompatiblePowRoots p a ra)
    (hb : isCompatiblePowRoots p b rb) : isCompatiblePowRoots p (a / b) (fun n => ra n / rb n) :=
  ⟨by simp [ha.1, hb.1], fun n => by simp only [div_pow, ha.2 n, hb.2 n]⟩

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
