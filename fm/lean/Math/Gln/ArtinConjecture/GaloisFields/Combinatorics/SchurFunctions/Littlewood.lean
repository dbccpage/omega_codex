import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.LittlewoodSum
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.IntegralJacobiTrudi
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace ArtinGaloisProofs.LittlewoodSchurIdentity

theorem schurPolynomial_eq_integralJacobiTrudi {N : ℕ} (l : Fin N → ℕ) (hl : Antitone l) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP l = IntegralJacobiTrudi l := by
  have h : ∃ P, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt (fun i : Fin N => l i + (N - 1 - i.val)) =
      P * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt (fun i : Fin N => N - 1 - i.val) := ⟨IntegralJacobiTrudi l, key l hl⟩
  rw [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP, dif_pos h]
  exact mul_right_cancel₀ alternantPolynomial_ne (h.choose_spec.symm.trans (key l hl))

theorem schur_eq {n : ℕ} (l : PaddedPartition n) (y : Fin (n + 1) → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) y = RankinSelbergTheory.JT (toD l).1 y := by
  have h0 : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.lo (fun i => (l.1 i : ℤ)) = 0 := by
    rw [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.lo, dif_pos (Nat.succ_pos n)]
    have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [this, l.2.2]; rfl
  rw [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur, h0, zpow_zero, one_mul]
  have e : (fun i => ((l.1 i : ℤ) - 0).toNat) = l.1 := funext fun i => by simp
  rw [e, schurPolynomial_eq_integralJacobiTrudi l.1 l.2.1, ev_map, eval_map_integralJacobiTrudi]
  rfl

end ArtinGaloisProofs.LittlewoodSchurIdentity

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.truncatedLittlewoodIdentity_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.TruncatedLittlewoodIdentity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.TruncatedLittlewoodIdentity
  intro m y hy
  have h := ArtinGaloisProofs.LittlewoodSchurIdentity.all hy
  convert h using 1
  · funext l
    exact ArtinGaloisProofs.LittlewoodSchurIdentity.schur_eq l y
  · rw [ArtinGaloisProofs.LittlewoodSchurIdentity.pairs (fun i j => (1 - y i * y j)⁻¹), ArtinGaloisProofs.LittlewoodSchurIdentity.LittlewoodRightSide, CMBaseChange.DN, CMBaseChange.PairDenominator]
    simp only [prod_inv_distrib, mul_inv]
    ring
