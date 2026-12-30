import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.RatioConjugation

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section Bas3

variable {p : ℕ} [Fact p.Prime] {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

theorem teichmullerMapData_om_one (om : TeichmullerMapData kk p) : om.om 1 = 1 := by
  have h1 := om.mul 1 1
  rw [one_mul] at h1
  obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
  have hp : 2 ≤ p ^ n := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ ≤ p ^ n := Nat.le_self_pow (by omega) p
  by_cases h : om.om 1 = 0
  · rw [h, zero_pow (by omega)] at hr; exact absurd hr zero_ne_one
  · exact (mul_left_cancel₀ h (h1.symm.trans (mul_one _).symm))

theorem teichmullerMapData_om_pow (om : TeichmullerMapData kk p) (x : AlgebraicClosure kk) (j : ℕ) :
    om.om (x ^ j) = om.om x ^ j := by
  induction j with
  | zero => simp [teichmullerMapData_om_one]
  | succ j ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem ioT_one_eq_one {om : TeichmullerMapData kk p} {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) :
    ioT io 1 = 1 := by
  unfold ioT
  rw [dif_pos (Subring.one_mem _)]
  exact io.map_one

theorem resBas3_chi_H {om : TeichmullerMapData kk p} {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Om → AlgebraicClosure kk} (hep : IsConstantsRingBijection p kk Om ep) {y : Om} (hy0 : y ≠ 0)
    {g : Om ≃ₐ[K] Om} (hg : FixesRootAndConstants p y g) : chi om io ep y g = 1 := by
  unfold chi
  rw [hg.1, div_self hy0, hep.2.1, teichmullerMapData_om_one, ioT_one_eq_one]

theorem constantsRingBijection_map_pow_of_root {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {ep : Om → AlgebraicClosure kk}
    (hep : IsConstantsRingBijection p kk Om ep) {z : Om} (hz : z ^ (Q - 1) = 1) (j : ℕ) : ep (z ^ j) = ep z ^ j := by
  have hk : ∀ i, z ^ i ∈ kO Om p := fun i =>
    mem_kO_of_pow_sub_one_eq_one hQ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])
  induction j with
  | zero => simp [hep.2.1]
  | succ j ih => rw [pow_succ, (hep.2.2 _ (hk j) _ (by simpa using hk 1)).2, ih, pow_succ]

theorem resBas3_chi_pow {om : TeichmullerMapData kk p} {Q l : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m)
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Om → AlgebraicClosure kk} (hep : IsConstantsRingBijection p kk Om ep) {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (g : Om ≃ₐ[K] Om) {N : ℕ} (hN : (Q - 1) ∣ N) :
    chi om io ep y g ^ N = 1 := by
  obtain ⟨hz, -⟩ := resBas_ratio (K := K) hy0 hy g
  set z := g y / y
  have hQ1 : 1 ≤ Q := by
    obtain ⟨m, hm, rfl⟩ := hQ
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hez : ep z ^ (Q - 1) = 1 := by rw [← constantsRingBijection_map_pow_of_root hQ hep hz, hz, hep.2.1]
  have hmem : om.om (ep z) ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) := by
    apply Subring.subset_closure
    refine ⟨ep z, ?_, rfl⟩
    show ep z ^ Q = ep z
    calc ep z ^ Q = ep z ^ (Q - 1) * ep z := by rw [← pow_succ]; congr 1; omega
      _ = ep z := by rw [hez, one_mul]
  have h1 : chi om io ep y g ^ (Q - 1) = 1 := by
    unfold chi
    unfold ioT
    rw [dif_pos hmem, ← map_pow]
    have : (⟨om.om (ep z), hmem⟩ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) ^ (Q - 1) = 1 := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      rw [← teichmullerMapData_om_pow, hez, teichmullerMapData_om_one]
    rw [this, map_one]
  obtain ⟨j, rfl⟩ := hN
  rw [pow_mul, h1, one_pow]

theorem Ph_pow_apply_eq_chi_pow_mul_conj (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) (N : ℕ)
    (ka : (Om ≃ₐ[K] Om) → ZMod l) (h : Om ≃ₐ[K] Om) :
    ((TwistedConjugationOperator om io ep y ga) ^ N) ka h = chi om io ep y ga ^ N * ka (ga ^ N * h * (ga ^ N)⁻¹) := by
  induction N generalizing ka with
  | zero => simp
  | succ N ih =>
    have e : ga ^ (N + 1) * h * (ga ^ (N + 1))⁻¹ = ga * (ga ^ N * h * (ga ^ N)⁻¹) * ga⁻¹ := by
      group
    rw [pow_succ, Module.End.mul_apply, ih, e]
    simp only [TwistedConjugationOperator, LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul]
    ring

end Bas3

end LFunctionModPrime
end G
end PadicSections
