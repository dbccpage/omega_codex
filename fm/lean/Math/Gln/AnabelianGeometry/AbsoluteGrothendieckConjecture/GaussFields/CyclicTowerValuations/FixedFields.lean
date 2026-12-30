import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.KummerClassStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.Trace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

section zp

variable {p : ℕ} [Fact p.Prime]

theorem zmod_zero_iff (m : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem toZModPow_eq_iff_pow_dvd_sub₃ (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ x - y := by
  rw [← zmod_zero_iff, map_sub, sub_eq_zero]

end zp

section fix

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem fixes_root_iff_pow_dvd_kummer {K : Subfield CC} {ε r : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {κ : isometricAutFixing K → ℤ_[p]} (hκ : isKummerMap K ε r κ) (hr : ∀ n, r n ≠ 0)
    (σ : isometricAutFixing K) (m : ℕ) : σ.1 (r m) = r m ↔ (p : ℤ_[p]) ^ m ∣ κ σ := by
  rw [← zmod_zero_iff, hκ σ m]
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have : NeZero (p ^ m) := ⟨hp.ne'⟩
  constructor
  · intro h
    have h1 : ε m ^ (PadicInt.toZModPow m (κ σ)).val = 1 :=
      mul_right_cancel₀ (hr m) (h.trans (one_mul (r m)).symm)
    rw [(isCompatibleRootsOfUnity_isPrimitiveRoot hε m).pow_eq_one_iff_dvd] at h1
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _))
  · intro h
    rw [h, ZMod.val_zero, pow_zero, one_mul]

def fixedFieldOfPredicate (S : gaussFieldSetting p CC) (Q : isometricAutFixing S.FF → Prop) : Subfield CC where
  carrier := {x | ∀ σ, Q σ → σ.1 x = x}
  mul_mem' := by
    intro a b ha hb σ hσ
    change σ.1 (a * b) = a * b
    rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := by
    intro σ _
    exact map_one _
  add_mem' := by
    intro a b ha hb σ hσ
    change σ.1 (a + b) = a + b
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := by
    intro σ _
    exact map_zero _
  neg_mem' := by
    intro a ha σ hσ
    change σ.1 (-a) = -a
    rw [map_neg, ha σ hσ]
  inv_mem' := by
    intro a ha σ hσ
    change σ.1 a⁻¹ = a⁻¹
    rw [map_inv₀, ha σ hσ]

theorem mem_fixedFieldOfPredicate (S : gaussFieldSetting p CC) (Q : isometricAutFixing S.FF → Prop) (x : CC) :
    x ∈ fixedFieldOfPredicate S Q ↔ ∀ σ, Q σ → σ.1 x = x := Iff.rfl

theorem fixedFieldOfPredicate_closed (S : gaussFieldSetting p CC) (Q : isometricAutFixing S.FF → Prop) :
    IsClosed (fixedFieldOfPredicate S Q : Set CC) := by
  have : (fixedFieldOfPredicate S Q : Set CC) = ⋂ σ : isometricAutFixing S.FF, ⋂ (_ : Q σ), {x | σ.1 x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    exact mem_fixedFieldOfPredicate S Q x
  rw [this]
  exact isClosed_iInter fun σ => isClosed_iInter fun _ =>
    isClosed_eq (isometricAutFixing_cont σ) continuous_id

theorem FF_le_fixedFieldOfPredicate (S : gaussFieldSetting p CC) (Q : isometricAutFixing S.FF → Prop) : S.FF ≤ fixedFieldOfPredicate S Q :=
  fun _ hx σ _ => isometricAutFixing_fix σ hx

def fixedFieldOfPowDvd (S : gaussFieldSetting p CC) (P : isometricAutFixing S.FF → ℤ_[p]) (a n : ℕ) : Subfield CC :=
  fixedFieldOfPredicate S (fun σ => (p : ℤ_[p]) ^ (a + n) ∣ P σ)

theorem mem_fixedFieldOfPowDvd (S : gaussFieldSetting p CC) (P : isometricAutFixing S.FF → ℤ_[p]) (a n : ℕ) (x : CC) :
    x ∈ fixedFieldOfPowDvd S P a n ↔ ∀ σ, (p : ℤ_[p]) ^ (a + n) ∣ P σ → σ.1 x = x := Iff.rfl

theorem isometricAutFixing_pow_apply_of_fixed {K : Subfield CC} (g : isometricAutFixing K) (x : CC) (hx : g.1 x = x) (k : ℕ) :
    (g ^ k).1 x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, isometricAutFixing_mul_apply, hx, ih]

theorem isometricAutFixing_coe_pow_apply {K : Subfield CC} (g : isometricAutFixing K) (k : ℕ) (x : CC) :
    (g ^ k).1 x = (g.1 ^ k) x := rfl

end fix

section hom

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]

theorem kummer_limit_map_mul (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {P : isometricAutFixing S.FF → ℤ_[p]} {f : ℕ → CC} {rf : ℕ → ℕ → CC} {κf : ℕ → isometricAutFixing S.FF → ℤ_[p]}
    (hf : ∀ k, f k ≠ 0 ∧ isCompatiblePowRoots p (f k) (rf k) ∧ isKummerMap S.FF ε (rf k) (κf k))
    (hP : ∀ k σ, PadicInt.toZModPow k (P σ) = PadicInt.toZModPow k (κf k σ))
    (σ τ : isometricAutFixing S.FF) : P (σ * τ) = P σ + P τ := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  rw [map_add, hP n, hP n, hP n,
    kummer_add S hε (isCompatiblePowRoots_ne_zero (hf n).2.1 (hf n).1) (hf n).2.2 σ τ, map_add]

end hom

section homs

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {P : G → ℤ_[p]}

theorem additive_padic_map_one (hmul : ∀ σ τ, P (σ * τ) = P σ + P τ) : P 1 = 0 := by
  have := hmul 1 1
  rw [mul_one] at this
  linear_combination -this

theorem map_inv_eq_neg_of_map_mul_eq_add₂ (hmul : ∀ σ τ, P (σ * τ) = P σ + P τ) (σ : G) : P σ⁻¹ = - P σ := by
  have := hmul σ⁻¹ σ
  rw [inv_mul_cancel, additive_padic_map_one hmul] at this
  linear_combination -this

theorem map_pow_eq_natCast_mul_of_map_mul_eq_add (hmul : ∀ σ τ, P (σ * τ) = P σ + P τ) (σ : G) (k : ℕ) :
    P (σ ^ k) = (k : ℤ_[p]) * P σ := by
  induction k with
  | zero => simp [additive_padic_map_one hmul]
  | succ k ih =>
    rw [pow_succ, hmul, ih]
    push_cast
    ring

end homs

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

end
