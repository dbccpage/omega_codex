import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.ThetaIterate
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.UnipotentPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaUnipotentCondition

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval LocalizedSubring ThetaIterateSubring

variable {X : FrobeniusLevelData}

variable {La : Finset X.A} {S : X.A}

theorem a7a (hX : X.IsFrobeniusLevelData) {n0 : ℕ} {x0 : Fin X.t → ℕ} (hG : X.Good n0 x0) (hC : IsIntegralLiftChoice X La S)
    (D : Polynomial X.Wk) (hD : X.NzP D) :
    ∃ m0 : ℕ, ∀ r ∈ LocalizedAwaySubring hC, X.EvalAtCoordinate X.D0 ^ m0 * r ∈ TT hX n0 x0 D hC := by
  have OmE : ∀ z ∈ ThetaIterateSpan X n0 x0 D La, (X.Dt.y * X.EvalAtCoordinate X.D0) * z ∈ ThetaIterateSpan X n0 x0 D La := by
    intro z hz; rw [ThetaImageClearingDenominators.E_eq]; exact aeval_y_mul_mem_Om hX n0 x0 D hC _ hz
  obtain ⟨m0, hm0⟩ := PsiBaseSubring.unif La
    (fun l C => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * l ∈ ThetaIterateSpan X n0 x0 D La)
    (fun l C h => by rw [pow_succ', mul_assoc]; exact OmE _ h)
    (fun l _ => ThetaImageClearingDenominators.a6 hX hG hC D hD l)
  have hR0 : ∀ r ∈ R0 X La, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * r ∈ ThetaIterateSpan X n0 x0 D La := by
    intro r hr
    refine Submodule.span_induction
      (p := fun r _ => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * r ∈ ThetaIterateSpan X n0 x0 D La) ?_ ?_ ?_ ?_ hr
    · rintro z ⟨j, l, hl, rfl⟩
      rw [mul_left_comm]; exact y_pow_mul_mem_Om hX n0 x0 D hC j (hm0 l hl)
    · rw [mul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  obtain ⟨-, -, -, -, -, -, ⟨m1, z, hz, hm1⟩, -⟩ := id hC
  refine ⟨m0, fun r hr => ?_⟩
  obtain ⟨i, hi⟩ := hr
  refine ⟨m1 * m0 + i, ?_⟩
  have e : S ^ (m1 * m0 + i) * (X.EvalAtCoordinate X.D0 ^ m0 * r) =
      (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * (z ^ m0 * (S ^ i * r)) := by
    rw [pow_add, pow_mul, hm1]; ring
  rw [e]; exact hR0 _ (mul_mem' hC (pow_mem' hC hz _) hi)

def G1P : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∀ (La : Finset X.A) (S : X.A) (hC : IsIntegralLiftChoice X La S),
    ∀ u u' : List (Fin X.t → ℕ), u.Perm u' →
      ∃ (b : ℕ) (r π : X.A), r ∈ LocalizedAwaySubring hC ∧ π ∈ LocalizedAwaySubring hC ∧ π ∈ X.pA ∧
        ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j) - 1) ^ b =
          X.EvalAtCoordinate X.D0 * r + π

theorem uni (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (ρ : X.A) (hρ : ρ ∈ LocalizedAwaySubring hC) (b : ℕ) (r π : X.A)
    (hr : r ∈ LocalizedAwaySubring hC) (hπ : π ∈ LocalizedAwaySubring hC) (hπp : π ∈ X.pA) (he : (ρ - 1) ^ b = X.EvalAtCoordinate X.D0 * r + π)
    (m : ℕ) : ∃ N0, ∀ N, N0 ≤ N → ∃ r' ∈ LocalizedAwaySubring hC, ρ ^ (X.p ^ N) - 1 = X.EvalAtCoordinate X.D0 ^ m * r' := by
  set R := LocalizedAwaySubring hC
  let d : R := ⟨X.EvalAtCoordinate X.D0, Dy_mem_RR hC _⟩
  let ε : R := ⟨ρ - 1, R.sub_mem hρ R.one_mem⟩
  let I : Ideal R := Ideal.span {d} ⊔ Ideal.comap R.subtype X.pA
  let J : Ideal R := Ideal.span {d ^ m}
  have hεb : ε ^ b ∈ I := by
    have : ε ^ b = d * ⟨r, hr⟩ + ⟨π, hπ⟩ := Subtype.ext (by simpa [ε, d] using he)
    rw [this]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      (Ideal.mem_sup_right (by simpa using hπp))
  have hp : ((X.p : ℕ) : R) ∈ I := Ideal.mem_sup_right (by simpa using PAdicIdealPowers.natCast_prime_mem_ideal hX)
  have hIJ : I ^ (m + X.κ) ≤ J := by
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow]
    · refine (Ideal.le_comap_pow _ _).trans ?_
      rw [PAdicIdealPowers.pA_pow_kappa_eq_bot hX]
      intro z hz
      have : (z : X.A) = 0 := by simpa using hz
      have hz0 : z = 0 := Subtype.ext this
      rw [hz0]; exact zero_mem _
  obtain ⟨N0, hN0⟩ := OneAddPowMem.one_add_pow_mem X.p ε I J b (m + X.κ) hεb hp hIJ
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hN0 N hN)
  refine ⟨w, w.2, ?_⟩
  have := congrArg Subtype.val hw
  simp only [ε, d] at this
  push_cast at this
  rw [add_sub_cancel] at this
  rw [← this, mul_comm]

end ThetaUnipotentCondition
end Hzk
end G
end PadicSections
