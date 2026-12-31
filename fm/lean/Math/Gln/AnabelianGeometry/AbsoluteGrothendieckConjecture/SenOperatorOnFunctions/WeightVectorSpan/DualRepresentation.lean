import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eq_zero_of_forall_prime_pow_dvd (x : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  refine (PadicInt.ext_of_toZModPow (p := p)).1 fun n => ?_
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact h n

theorem matrix_rep_map_one {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (padicInertiaSubgroup p)}
    {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hB : isContinuousPadicRep p H B) : B 1 = 1 := by
  ext i j
  exact sub_eq_zero.1 (eq_zero_of_forall_prime_pow_dvd p _ fun n => (hB.2 n).self_of_nhds (one_mem H) i j)

theorem isContinuousPadicRep_inv_mul_self {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (padicInertiaSubgroup p)}
    {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hB : isContinuousPadicRep p H B) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) :
    B σ⁻¹ * B σ = 1 := by
  rw [← hB.1 _ (inv_mem hσ) _ hσ, inv_mul_cancel, matrix_rep_map_one p hB]

def dualMatrixRep {I : Type} (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) : padicInertiaSubgroup p → Matrix I I ℤ_[p] :=
  fun σ => (B σ⁻¹).transpose

theorem dualMatrixRep_rep {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (padicInertiaSubgroup p)}
    {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hB : isContinuousPadicRep p H B) : isContinuousPadicRep p H (dualMatrixRep p B) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun n => ?_⟩
  · simp only [dualMatrixRep, _root_.mul_inv_rev]
    rw [hB.1 _ (inv_mem hτ) _ (inv_mem hσ), Matrix.transpose_mul]
  · have ht : Tendsto (fun σ : padicInertiaSubgroup p => σ⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv.tendsto (1 : padicInertiaSubgroup p))
    filter_upwards [ht.eventually (hB.2 n)] with σ h hσ i j
    have e : (1 : Matrix I I ℤ_[p]) i j = (1 : Matrix I I ℤ_[p]) j i := by
      by_cases hij : i = j
      · subst hij; rfl
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
    simp only [dualMatrixRep, Matrix.transpose_apply]
    rw [e]
    exact h (inv_mem hσ) j i

theorem pairing_mulVec_inv_transpose {I : Type} [Fintype I] [DecidableEq I] (M N : Matrix I I ℂ_[p]) (hNM : N * M = 1)
    (x y : I → ℂ_[p]) :
    ∑ i, (∑ j, M i j * x j) * (∑ l, N l i * y l) = ∑ i, x i * y i := by
  change (M *ᵥ x) ⬝ᵥ (Nᵀ *ᵥ y) = x ⬝ᵥ y
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hNM, one_mulVec]
