import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.TensorExpansion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lim178
noncomputable section
attribute [local instance] ArtinGalois.BdRPlusMapByLevels.padicIntAlgebraBdRPlus

section B
variable {p : ℕ} [Fact p.Prime]

theorem unit_B (c : ℤ_[p]) (hc : c ≠ 0) : IsUnit (algebraMap ℤ_[p] (BdRPlus p) c) := by
  have h := congrArg (algebraMap ℤ_[p] (BdRPlus p)) (PadicInt.unitCoeff_spec hc)
  rw [h, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hc).isUnit.map _).mul (PadicHodge.G.isUnit_p_bdRPlus.pow _)

theorem unit_D (k : ℕ) (c : ℤ_[p]) (hc : c ≠ 0) : IsUnit (algebraMap ℤ_[p] (BdRPlusTruncation p k) c) :=
  (unit_B c hc).map (Ideal.Quotient.mk (ThetaKernelPower p k))

theorem deRhamIdeal_eq_span_pow (k : ℕ) : ThetaKernelPower p k = Ideal.span {PadicHodge.G.xiBdRPlus p} ^ k := by
  unfold ThetaKernelPower; rw [PadicHodge.G.kerP_eq, Ideal.map_span, Set.image_singleton]; rfl

theorem deRhamIdeal_antitone {m n : ℕ} (h : m ≤ n) : ThetaKernelPower p n ≤ ThetaKernelPower p m := by
  unfold ThetaKernelPower; exact Ideal.pow_le_pow_right h

theorem eq_zero_of_forall_mem_deRhamIdeal (x : BdRPlus p) (h : ∀ k, x ∈ ThetaKernelPower p k) : x = 0 := by
  refine IsHausdorff.haus' (I := Ideal.span {PadicHodge.G.xiBdRPlus p}) x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← deRhamIdeal_eq_span_pow]; exact h n

theorem exists_lift_of_compatible_deRhamIdeal (y : ∀ k, BdRPlusTruncation p k)
    (hy : ∀ k (b : BdRPlus p), Ideal.Quotient.mk (ThetaKernelPower p (k + 1)) b = y (k + 1) → Ideal.Quotient.mk (ThetaKernelPower p k) b = y k) :
    ∃ L : BdRPlus p, ∀ k, Ideal.Quotient.mk (ThetaKernelPower p k) L = y k := by
  choose x hx using fun k => Ideal.Quotient.mk_surjective (y k)
  have step : ∀ k, x (k + 1) - x k ∈ ThetaKernelPower p k := fun k => by
    rw [← Ideal.Quotient.eq, hx k]; exact hy k _ (hx (k + 1))
  have mono : ∀ m n, m ≤ n → x n - x m ∈ ThetaKernelPower p m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := Submodule.add_mem _ (deRhamIdeal_antitone hmn (step n)) ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {PadicHodge.G.xiBdRPlus p}) x (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← deRhamIdeal_eq_span_pow, ← neg_sub]
    exact Submodule.neg_mem _ (mono m n hmn))
  refine ⟨L, fun k => ?_⟩
  rw [← hx k, Ideal.Quotient.eq, ← neg_sub]
  have := SModEq.sub_mem.1 (hL k)
  rw [smul_eq_mul, Ideal.mul_top, ← deRhamIdeal_eq_span_pow] at this
  exact Submodule.neg_mem _ this

end B
end
end ArtinGaloisProofs.lim178
