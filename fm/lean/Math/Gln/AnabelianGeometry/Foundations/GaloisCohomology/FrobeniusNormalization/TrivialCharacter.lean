import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.ValuationUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FieldSizeExponents

noncomputable section

namespace PadicSections
namespace G
namespace TameCharacterTriviality

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem Qb_sub_one_pos_coprime_dvd (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (hO : OmAx l D) (b : ℕ) :
    0 < Qb l D b - 1 ∧ Nat.Coprime (Qb l D b - 1) p ∧ l ^ b ∣ Qb l D b - 1 := by
  obtain ⟨a, ha, hq⟩ := ConstantFieldTowerCard.exists_Qb_eq_prime_pow (D := D) hp hl hpl b
  have h1 : 2 ≤ p ^ a := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  refine ⟨by omega, ?_, ConstantFieldTowerCard.pow_dvd_Qb_sub_one hp hl hpl hO b⟩
  rw [hq, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h2 : p ∣ p ^ a := dvd_pow_self p ha.ne'
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right (by omega) h2).1 h))

theorem nontriv (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {si si' : Cl K → Cl K} (hau : IsInverseConstantAutPair p si si') {g : GK K}
    {f : Cl K} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (hg : ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      ∀ w : Cl K, w ^ N = f → g w = ze ^ n * w)
    {C : ℕ} (hC : Nat.Coprime C l) (X : ℕ → Cl K)
    (hid : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f → X b ^ C = si (g w / w) ^ C) :
    ∃ b, 1 ≤ b ∧ ∀ C₂ : ℕ, Nat.Coprime C₂ l →
      X b ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1) * C₂) ≠ 1 := by
  set b := n.natAbs + 1 with hb
  obtain ⟨h0, hcop, hdv⟩ := Qb_sub_one_pos_coprime_dvd (D := D) hp hl hpl hO b
  obtain ⟨ze, hze, hact⟩ := hg _ h0 hcop
  have hX := TwistPrimePartEvaluation.eval_at h0 hf hact (hid b (by omega))
  refine ⟨b, by omega, fun C₂ hC₂ hX2 => ?_⟩
  have hlt : n.natAbs < l ^ b := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hl.one_lt).le
  exact TwistPrimePartEvaluation.false_of_primary_part_pow_eq_one hau hl h0 hze hn hdv hlt hC hC₂ hX hX2

theorem triv (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {si si' : Cl K → Cl K} (hau : IsInverseConstantAutPair p si si') {g : GK K}
    {f : Cl K} (hf : f ≠ 0)
    (hg : ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      ∀ w : Cl K, w ^ N = f → g w = ze ^ (0 : ℤ) * w)
    {C : ℕ} (X : ℕ → Cl K)
    (hid : ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f → X b ^ C = si (g w / w) ^ C) :
    ∀ b, 1 ≤ b → X b ^ C = 1 := by
  intro b hb
  obtain ⟨h0, hcop, -⟩ := Qb_sub_one_pos_coprime_dvd (D := D) hp hl hpl hO b
  obtain ⟨ze, -, hact⟩ := hg _ h0 hcop
  rw [TwistPrimePartEvaluation.eval_at h0 hf hact (hid b hb), zpow_zero, hau.2.2.2.1, one_pow]

end TameCharacterTriviality
end G
end PadicSections
