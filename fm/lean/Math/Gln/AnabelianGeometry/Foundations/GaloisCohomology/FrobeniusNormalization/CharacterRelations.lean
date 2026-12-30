import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.PrimitiveRootExtension

noncomputable section

namespace PadicSections
namespace G
namespace TwistRelationsAtZeros

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem rel_s1 (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {si si' si₀ si₀' siz siz' : Cl K → Cl K}
    (hau : IsInverseConstantAutPair p si si') (hau₀ : IsInverseConstantAutPair p si₀ si₀') (hauz : IsInverseConstantAutPair p siz siz') {g : GK K}
    {f1 f0 fz : Cl K} (hf1 : f1 ≠ 0) (hf0 : f0 ≠ 0) (hfz : fz ≠ 0) {n1 nz : ℤ}
    (hact : ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      (∀ w : Cl K, w ^ N = f1 → g w = ze ^ n1 * w) ∧
      (∀ w : Cl K, w ^ N = f0 → g w = ze ^ (0 : ℤ) * w) ∧
      (∀ w : Cl K, w ^ N = fz → g w = ze ^ nz * w))
    {Ct C0 Cz : ℕ} (X Y Z : ℕ → Cl K)
    (hX : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f1 → X b ^ Ct = si (g w / w) ^ Ct)
    (hY : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f0 → Y b ^ C0 = si₀ (g w / w) ^ C0)
    (hZ : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = fz → Z b ^ Cz = siz (g w / w) ^ Cz)
    (hmul : ∀ b, 1 ≤ b → X b = Z b * Y b) :
    TwistPowerRelation l D si siz (n1 * ((Ct * C0 * Cz : ℕ) : ℤ)) (nz * ((Ct * C0 * Cz : ℕ) : ℤ)) := by
  intro b hb x hx
  obtain ⟨h0, hcop, -⟩ := TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd (D := D) hp hl hpl hO b
  obtain ⟨ze, hze, a1, a0, az⟩ := hact _ h0 hcop
  have eX := TwistPrimePartEvaluation.eval_at h0 hf1 a1 (hX b hb)
  have eY := TwistPrimePartEvaluation.eval_at h0 hf0 a0 (hY b hb)
  have eZ := TwistPrimePartEvaluation.eval_at h0 hfz az (hZ b hb)
  rw [zpow_zero, hau₀.2.2.2.1, one_pow] at eY
  have key : si (ze ^ n1) ^ (Ct * C0 * Cz) = siz (ze ^ nz) ^ (Ct * C0 * Cz) := by
    have r1 : Ct * C0 * Cz = Ct * (C0 * Cz) := by ring
    have r2 : Ct * C0 * Cz = C0 * (Ct * Cz) := by ring
    have r3 : Ct * C0 * Cz = Cz * (Ct * C0) := by ring
    have hXC : X b ^ (Ct * C0 * Cz) = si (ze ^ n1) ^ (Ct * C0 * Cz) := by
      rw [r1, pow_mul (X b), pow_mul (si _), eX]
    have hZC : Z b ^ (Ct * C0 * Cz) = siz (ze ^ nz) ^ (Ct * C0 * Cz) := by
      rw [r3, pow_mul (Z b), pow_mul (siz _), eZ]
    have hYC : Y b ^ (Ct * C0 * Cz) = 1 := by rw [r2, pow_mul (Y b), eY, one_pow]
    rw [← hXC, ← hZC, hmul b hb, mul_pow, hYC, mul_one]
  rw [PrimitiveRootIdentityExtension.autK_zpow_pow_eq hau h0 hze.pow_eq_one, PrimitiveRootIdentityExtension.autK_zpow_pow_eq hauz h0 hze.pow_eq_one] at key
  exact PrimitiveRootIdentityExtension.to_all hau hauz h0 hze key x hx

theorem rel_s2 (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {si si' si₀ si₀' siz siz' : Cl K → Cl K}
    (hau : IsInverseConstantAutPair p si si') (hau₀ : IsInverseConstantAutPair p si₀ si₀') (hauz : IsInverseConstantAutPair p siz siz') {g : GK K}
    {f1 f0 fz : Cl K} (hf1 : f1 ≠ 0) (hf0 : f0 ≠ 0) (hfz : fz ≠ 0) {n2 nz : ℤ}
    (hact : ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      (∀ w : Cl K, w ^ N = f1 → g w = ze ^ (0 : ℤ) * w) ∧
      (∀ w : Cl K, w ^ N = f0 → g w = ze ^ n2 * w) ∧
      (∀ w : Cl K, w ^ N = fz → g w = ze ^ nz * w))
    {Ct C0 Cz : ℕ} (X Y Z : ℕ → Cl K)
    (hX : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f1 → X b ^ Ct = si (g w / w) ^ Ct)
    (hY : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f0 → Y b ^ C0 = si₀ (g w / w) ^ C0)
    (hZ : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = fz → Z b ^ Cz = siz (g w / w) ^ Cz)
    (hmul : ∀ b, 1 ≤ b → X b = Z b * Y b) :
    TwistPowerRelation l D si₀ siz (-(n2 * ((Ct * C0 * Cz : ℕ) : ℤ))) (nz * ((Ct * C0 * Cz : ℕ) : ℤ)) := by
  intro b hb x hx
  obtain ⟨h0, hcop, -⟩ := TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd (D := D) hp hl hpl hO b
  obtain ⟨ze, hze, a1, a0, az⟩ := hact _ h0 hcop
  have eX := TwistPrimePartEvaluation.eval_at h0 hf1 a1 (hX b hb)
  have eY := TwistPrimePartEvaluation.eval_at h0 hf0 a0 (hY b hb)
  have eZ := TwistPrimePartEvaluation.eval_at h0 hfz az (hZ b hb)
  rw [zpow_zero, hau.2.2.2.1, one_pow] at eX
  have key : siz (ze ^ nz) ^ (Ct * C0 * Cz) * si₀ (ze ^ n2) ^ (Ct * C0 * Cz) = 1 := by
    have r1 : Ct * C0 * Cz = Ct * (C0 * Cz) := by ring
    have r2 : Ct * C0 * Cz = C0 * (Ct * Cz) := by ring
    have r3 : Ct * C0 * Cz = Cz * (Ct * C0) := by ring
    have hZC : Z b ^ (Ct * C0 * Cz) = siz (ze ^ nz) ^ (Ct * C0 * Cz) := by
      rw [r3, pow_mul (Z b), pow_mul (siz _), eZ]
    have hYC : Y b ^ (Ct * C0 * Cz) = si₀ (ze ^ n2) ^ (Ct * C0 * Cz) := by
      rw [r2, pow_mul (Y b), pow_mul (si₀ _), eY]
    rw [← hZC, ← hYC, ← mul_pow, ← hmul b hb, r1, pow_mul (X b), eX, one_pow]
  rw [PrimitiveRootIdentityExtension.autK_zpow_pow_eq hau₀ h0 hze.pow_eq_one, PrimitiveRootIdentityExtension.autK_zpow_pow_eq hauz h0 hze.pow_eq_one] at key
  have hz0 : ze ≠ 0 := hze.ne_zero h0.ne'
  have e1 : si₀ (ze ^ (-(n2 * ((Ct * C0 * Cz : ℕ) : ℤ)))) =
      siz (ze ^ (nz * ((Ct * C0 * Cz : ℕ) : ℤ))) := by
    rw [zpow_neg, RootsOfConstants.constantAutPair_inv hau₀ (PrimitiveRootIdentityExtension.zpow_mem h0 hze.pow_eq_one _)
      (zpow_ne_zero _ hz0)]
    push_cast
    exact (eq_inv_of_mul_eq_one_left key).symm
  exact PrimitiveRootIdentityExtension.to_all hau₀ hauz h0 hze e1 x hx

end TwistRelationsAtZeros
end G
end PadicSections
