import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.DegreeStatement

noncomputable section

namespace PadicSections
namespace G

private lemma prime_pow_succ_dvd_sub_one_of_zpow_eq_one {G : Type*} [Group G] (g : G) {r e k : ℕ} (hr : r.Prime)
    (hg : g ^ (r ^ e) = 1) (hne : g ^ (r ^ k) ≠ 1) {a : ℤ} (ha : g ^ (a - 1) = 1) :
    ((r ^ (k + 1) : ℕ) : ℤ) ∣ a - 1 := by
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hg)
  have hks : k + 1 ≤ s := by
    by_contra h
    apply hne
    rw [← orderOf_dvd_iff_pow_eq_one, hs]
    exact Nat.pow_dvd_pow r (by omega)
  have h2 : ((orderOf g : ℕ) : ℤ) ∣ a - 1 := orderOf_dvd_iff_zpow_eq_one.mpr ha
  rw [hs] at h2
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow r hks)) h2

theorem conjugateOfProRBoundedDegree_holds : ConjugateOfProRBoundedDegree := by
  unfold ConjugateOfProRBoundedDegree
  intro hLim P _ _ _ _ _ _ r v hr dg hdg x x' hord hdeg hval hcyc
  refine hLim P x x' ?_
  intro N _ hN
  obtain ⟨k, hk⟩ := hord N hN
  have hkK : (QuotientGroup.mk x : P ⧸ N) ^ (r ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hk, one_pow]
  have hN' : IsOpen ((N ⊓ (dg (r ^ (k + 1 + v))).ker : Subgroup P) : Set P) := by
    rw [Subgroup.coe_inf]; exact hN.inter (hdg _)
  obtain ⟨c, hc⟩ := hcyc (N ⊓ (dg (r ^ (k + 1 + v))).ker) hN'
  obtain ⟨c0, rfl⟩ := QuotientGroup.mk_surjective c
  have hmem : (QuotientGroup.mk x' : P ⧸ (N ⊓ (dg (r ^ (k + 1 + v))).ker)) ∈
      Subgroup.zpowers (QuotientGroup.mk c0 * QuotientGroup.mk x * (QuotientGroup.mk c0)⁻¹) := by
    rw [hc]; exact Subgroup.mem_zpowers _
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hEq : (QuotientGroup.mk (c0 * x ^ a * c0⁻¹) : P ⧸ (N ⊓ (dg (r ^ (k + 1 + v))).ker)) =
      QuotientGroup.mk x' := by
    rw [← ha, conj_zpow, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow]
  rw [QuotientGroup.eq] at hEq
  have hEqN : (c0 * x ^ a * c0⁻¹)⁻¹ * x' ∈ N := hEq.1
  have hEqK : (c0 * x ^ a * c0⁻¹)⁻¹ * x' ∈ (dg (r ^ (k + 1 + v))).ker := hEq.2
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, map_zpow, ← hdeg,
    mul_comm (dg _ c0), mul_assoc, mul_inv_cancel, mul_one] at hEqK
  have h1 : dg (r ^ (k + 1 + v)) x ^ (a - 1) = 1 := by
    rw [zpow_sub_one, hEqK, mul_inv_cancel]
  have hg : dg (r ^ (k + 1 + v)) x ^ (r ^ (k + 1 + v)) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hne : dg (r ^ (k + 1 + v)) x ^ (r ^ k) ≠ 1 := by
    have h := hval k
    have e : k + v + 1 = k + 1 + v := by omega
    rw [e] at h
    intro h'
    apply h
    rw [← toAdd_pow, h']
    rfl
  obtain ⟨t, ht⟩ := prime_pow_succ_dvd_sub_one_of_zpow_eq_one _ hr hg hne h1
  have hxa : (QuotientGroup.mk x : P ⧸ N) ^ a = QuotientGroup.mk x := by
    have : a = 1 + ((r ^ (k + 1) : ℕ) : ℤ) * t := by omega
    rw [this, zpow_add, zpow_one, zpow_mul, zpow_natCast, hkK, one_zpow, mul_one]
  have hN2 : (QuotientGroup.mk (c0 * x ^ a * c0⁻¹) : P ⧸ N) = QuotientGroup.mk x' :=
    QuotientGroup.eq.mpr hEqN
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow,
    hxa] at hN2
  exact isConj_iff.mpr ⟨_, hN2⟩

end G
end PadicSections

end
