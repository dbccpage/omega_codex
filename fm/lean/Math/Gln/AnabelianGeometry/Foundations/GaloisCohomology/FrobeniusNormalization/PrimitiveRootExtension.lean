import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.LevelRaising

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveRootIdentityExtension

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem core_contra (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {si si' : Cl K → Cl K} (hau : IsInverseConstantAutPair p si si') {g : GK K}
    {f1 : Cl K} (hf1 : f1 ≠ 0) {n1 : ℤ} (hn1 : n1 ≠ 0)
    (hact1 : ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      ∀ w : Cl K, w ^ N = f1 → g w = ze ^ n1 * w)
    {C1 : ℕ} (hC1 : Nat.Coprime C1 l) (X : ℕ → Cl K)
    (hid1 : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f1 → X b ^ C1 = si (g w / w) ^ C1)
    {C2 : ℕ} (hC2 : Nat.Coprime C2 l) (Y : ℕ → Cl K) (hY : ∀ b, 1 ≤ b → Y b ^ C2 = 1)
    (Z1 Z2 : ℕ → Cl K)
    (hZ1 : ∀ b, 1 ≤ b → Z1 b ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1)
    (hZ2 : ∀ b, 1 ≤ b → Z2 b ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1)
    (hmul : ∀ b, 1 ≤ b → Z1 b * X b = Z2 b * Y b) : False := by
  obtain ⟨b, hb, hNT⟩ := TameCharacterTriviality.nontriv (D := D) hp hl hpl hO hau hf1 hn1 hact1 hC1 X hid1
  apply hNT C2 hC2
  set e := (Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)
  have h1 : X b ^ e = Y b ^ e := by
    have := congrArg (· ^ e) (hmul b hb)
    simp only [mul_pow] at this
    rwa [show Z1 b ^ e = 1 from hZ1 b hb, show Z2 b ^ e = 1 from hZ2 b hb, one_mul, one_mul] at this
  rw [pow_mul, h1, ← pow_mul, mul_comm, pow_mul, hY b hb, one_pow]

theorem zpow_mem [Fact p.Prime] [CharP (Cl K) p] {N : ℕ} (hN : 0 < N) {ze : Cl K}
    (hze : ze ^ N = 1) (k : ℤ) : ze ^ k ∈ kSet (K := K) p := by
  refine RootsOfConstants.root_const hN (a := 1) ?_ ⟨1, le_rfl, by simp⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hze, one_zpow]

theorem autK_zpow_pow_eq [Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (hau : IsInverseConstantAutPair p si si')
    {N : ℕ} (hN : 0 < N) {ze : Cl K} (hze : ze ^ N = 1) (k : ℤ) (C : ℕ) :
    si (ze ^ k) ^ C = si (ze ^ (k * C)) := by
  rw [← TwistFrobeniusPower.autK_map_pow hau (zpow_mem hN hze k), ← zpow_natCast, ← zpow_mul]

theorem to_all [Fact p.Prime] [CharP (Cl K) p] {si si' s₁ s₁' : Cl K → Cl K}
    (hau : IsInverseConstantAutPair p si si') (hau₁ : IsInverseConstantAutPair p s₁ s₁') {N : ℕ} (hN : 0 < N) {ze : Cl K}
    (hze : IsPrimitiveRoot ze N) {a a₁ : ℤ} (h : si (ze ^ a) = s₁ (ze ^ a₁)) :
    ∀ x : Cl K, x ^ N = 1 → si (x ^ a) = s₁ (x ^ a₁) := by
  intro x hx
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, -, rfl⟩ := hze.eq_pow_of_pow_eq_one hx
  have e1 : (ze ^ i) ^ a = (ze ^ a) ^ i := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : (ze ^ i) ^ a₁ = (ze ^ a₁) ^ i := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [e1, e2, TwistFrobeniusPower.autK_map_pow hau (zpow_mem hN hze.pow_eq_one a),
    TwistFrobeniusPower.autK_map_pow hau₁ (zpow_mem hN hze.pow_eq_one a₁), h]

end PrimitiveRootIdentityExtension
end G
end PadicSections
