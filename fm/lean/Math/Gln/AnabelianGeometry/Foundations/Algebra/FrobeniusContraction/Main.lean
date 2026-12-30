import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Part01
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.PolynomialDegree

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusContractionMain

open Polynomial StableImageTrace

theorem contra0_holds : PadicSections.G.StableImageTrace.ContrA0 := by
  intro R _ p f κ hp hf hκ Y hY D _ h1 h2 hy
  refine ⟨(p ^ f) ^ κ, fun N => ?_⟩
  have hq : 0 < (p ^ f) := Nat.pos_of_ne_zero (NeZero.ne (p ^ f))
  set E0 : R[X] := X * ∏ a ∈ Y, (X - C a) with hE0
  set e := algebraMap R[X] (A0 R Y) E0 with he
  set K := (p ^ f) ^ (κ + 1) with hK
  have hKpos : 0 < K := pow_pos hq _
  set m := N / K + 1 with hm
  set M := (p ^ f) ^ κ * m with hM
  have hN' : N ≤ m * K := by
    have := Nat.lt_div_mul_add (a := N) hKpos; rw [hm, add_mul, one_mul]; omega
  have hMq : m * K = (p ^ f) * M := by rw [hK, hM, pow_succ]; ring
  have hMle : M ≤ N / (p ^ f) + (p ^ f) ^ κ := by
    have : (p ^ f) ^ κ * (N / K) ≤ N / (p ^ f) := by
      rw [Nat.le_div_iff_mul_le hq]
      calc (p ^ f) ^ κ * (N / K) * (p ^ f) = N / K * K := by rw [hK, pow_succ]; ring
        _ ≤ N := Nat.div_mul_le_self N K
    rw [hM, hm, mul_add, mul_one]; omega
  have hfrob := FrobeniusLinearPowers.frob_E_pow R p f κ hp hf hκ Y (fun a ha => (hY a ha).1)
  have hfrob' : (E0.comp (X ^ (p ^ f))) ^ ((p ^ f) ^ κ) = E0 ^ ((p ^ f) ^ (κ + 1)) := hfrob
  have hsu : D.si (e ^ M) = e ^ (m * K) := by
    rw [he, ← map_pow, PsiLinearMap.si_algebraMap_eq_comp_X_pow D h1 h2, ← map_pow, pow_comp, hM, pow_mul, hfrob', ← pow_mul]
    congr 2; rw [hK, mul_comm]
  have hu : IsUnit (e ^ M) := DenominatorFiltration.isUnit_E.pow M
  set w : A0 R Y := ((hu.unit⁻¹ : (A0 R Y)ˣ) : A0 R Y) with hw
  have hwu : w * e ^ M = 1 := by rw [hw]; exact hu.val_inv_mul
  have hswu : D.si w * e ^ (m * K) = 1 := by rw [← hsu, ← map_mul, hwu, map_one]
  suffices hs : PoleOrderFiltrationStep R Y N ≤ (PoleOrderFiltrationStep R Y (N / (p ^ f) + (p ^ f) ^ κ)).comap (PsiLinearMap.psiL D h2) by
    intro x hx; exact hs hx
  unfold PoleOrderFiltrationStep
  rw [Submodule.span_le]
  rintro z ⟨j, hj, hz⟩
  show PsiSemilinearData.psi D z ∈ PoleOrderFiltrationStep R Y (N / (p ^ f) + (p ^ f) ^ κ)
  set Q : R[X] := X ^ j * E0 ^ (m * K - N) with hQ
  have hzQ : z * e ^ (m * K) = algebraMap R[X] (A0 R Y) Q := by
    rw [show m * K = N + (m * K - N) by omega, pow_add, ← mul_assoc, hz,
      hQ, (algebraMap R[X] (A0 R Y)).map_mul (X ^ j), map_pow (algebraMap R[X] (A0 R Y)) X j,
      map_pow (algebraMap R[X] (A0 R Y)) E0]
  have hzs : z = D.si w * algebraMap R[X] (A0 R Y) Q := by
    rw [← hzQ, mul_comm z, ← mul_assoc, hswu, one_mul]
  have hdeg : Q.natDegree ≤ (p ^ f) * (M * (Y.card + 2)) := by
    refine natDegree_mul_le.trans ?_
    have h3 := natDegree_X_pow_le (R := R) j
    have h4 := (natDegree_pow_le (p := E0) (n := m * K - N)).trans
      (Nat.mul_le_mul_left (m * K - N) (DenominatorFiltration.natDeg_E (Y := Y)))
    have h5 : j + (m * K - N) * (Y.card + 1) ≤ m * K * (Y.card + 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN'
      rw [hk, Nat.add_sub_cancel_left]
      have : (N + k) * (Y.card + 2) = N * (Y.card + 2) + k * (Y.card + 1) + k := by ring
      omega
    rw [← mul_assoc, ← hMq]; omega
  obtain ⟨Q', hQ'd, hQ'⟩ := PolynomialDegree.psi_poly D h1 h2 hy _ Q hdeg
  have hpz : PsiSemilinearData.psi D z = w * algebraMap R[X] (A0 R Y) Q' := by
    rw [hzs, (SemilinearSection.semi_holds _ _ D _ 0 w).2, hQ']
  refine DenominatorFiltration.mono hMle (DenominatorFiltration.mem_FN_of_mul_pow_eq_algebraMap M Q' hQ'd _ ?_)
  rw [hpz, mul_comm w, mul_assoc, hwu, mul_one]

end FrobeniusContractionMain
end G
end PadicSections
