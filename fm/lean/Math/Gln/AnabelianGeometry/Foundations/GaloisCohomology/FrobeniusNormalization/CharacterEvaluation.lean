import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.RootsOfConstants

noncomputable section

namespace PadicSections
namespace G
namespace TwistPrimePartEvaluation

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem false_of_primary_part_pow_eq_one [Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si')
    (hl : l.Prime) {N : ℕ} (hN : 0 < N) {ze : Cl K} (hze : IsPrimitiveRoot ze N) {n : ℤ}
    (hn : n ≠ 0) {b : ℕ} (hlb : l ^ b ∣ N) (hnb : n.natAbs < l ^ b) {C C₂ : ℕ}
    (hC : Nat.Coprime C l) (hC₂ : Nat.Coprime C₂ l) {X : Cl K} (hX : X ^ C = si (ze ^ n) ^ C)
    (hX2 : X ^ (N / l ^ padicValNat l N * C₂) = 1) : False := by
  set e := C * (N / l ^ padicValNat l N * C₂) with he
  have hz : ze ^ n ∈ kSet (K := K) p := by
    refine RootsOfConstants.root_const hN (a := 1) ?_ ⟨1, le_rfl, by simp⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hze.pow_eq_one, one_zpow]
  have h1 : si (ze ^ n) ^ e = 1 := by
    rw [he, pow_mul, ← hX, ← pow_mul, mul_comm, pow_mul, hX2, one_pow]
  rw [← TwistFrobeniusPower.autK_map_pow h hz] at h1
  have k1 : (1 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, by simp⟩
  have h2 : (ze ^ n) ^ e = 1 :=
    RootsOfConstants.constantAutPair_inj h (pow_of_mem_kSet p hz e) k1 (h1.trans h.2.2.2.1.symm)
  rw [← zpow_natCast, ← zpow_mul] at h2
  have h3 := (hze.zpow_eq_one_iff_dvd _).1 h2
  have h4 : N ∣ n.natAbs * e := by
    have := Int.natAbs_dvd_natAbs.2 h3
    simpa [Int.natAbs_mul] using this
  have hN0 : N ≠ 0 := hN.ne'
  have hv : l ^ padicValNat l N ∣ N := pow_padicValNat_dvd
  have hcop : Nat.Coprime (l ^ padicValNat l N) e := by
    haveI : Fact l.Prime := ⟨hl⟩
    have c1 : Nat.Coprime l (N / l ^ padicValNat l N) := by
      have := Nat.coprime_ordCompl hl hN0
      rwa [Nat.factorization_def _ hl] at this
    refine Nat.Coprime.pow_left _ ?_
    exact Nat.Coprime.mul_right hC.symm (Nat.Coprime.mul_right c1 hC₂.symm)
  have h5 : l ^ padicValNat l N ∣ n.natAbs := hcop.dvd_of_dvd_mul_right (hv.trans h4)
  have h6 : b ≤ padicValNat l N := by
    haveI : Fact l.Prime := ⟨hl⟩
    exact (padicValNat_dvd_iff_le hN0).1 hlb
  have h7 : l ^ b ∣ n.natAbs := (pow_dvd_pow l h6).trans h5
  have h8 := Nat.le_of_dvd (Int.natAbs_pos.2 hn) h7
  omega

theorem eval_at {g : GK K} {N : ℕ} (hN : 0 < N) {f : Cl K} (hf : f ≠ 0) {ze : Cl K} {k : ℤ}
    (hg : ∀ w : Cl K, w ^ N = f → g w = ze ^ k * w) {si : Cl K → Cl K} {X : Cl K} {C : ℕ}
    (hall : ∀ w : Cl K, w ^ N = f → X ^ C = si (g w / w) ^ C) : X ^ C = si (ze ^ k) ^ C := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq f hN
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hf (by rw [← hw, zero_pow hN.ne'])
  rw [hall w hw, hg w hw, mul_div_assoc, div_self hw0, mul_one]

end TwistPrimePartEvaluation
end G
end PadicSections
