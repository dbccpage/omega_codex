import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.TwoSidedBounds
import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
set_option autoImplicit false
open Finset Filter
noncomputable section
namespace ArtinGaloisProofs.NewtonPowerSumBound
set_option maxHeartbeats 800000

theorem isSum_perm {x : LocalCorrespondence.LF} {N n : ℕ} (U : Fin N → LocalCorrespondence.WD x 1) (V : LocalCorrespondence.WD x n) (σ : Equiv.Perm (Fin N))
    (h : LocalCorrespondence.WD.IsSum U 0 V) : LocalCorrespondence.WD.IsSum (fun j => U (σ j)) 0 V := by
  obtain ⟨hn, j, hsup, hj⟩ := h
  refine ⟨hn, fun i => j (σ i), ?_, fun i => hj (σ i)⟩
  rw [← hsup]
  exact σ.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)

theorem rho_ne {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) (Φ : x.W) : V.ρ Φ 0 0 ≠ 0 := by
  intro h
  have h1 : V.ρ Φ * V.ρ Φ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 := congrFun (congrFun h1 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, h, zero_mul, Matrix.one_apply_eq] at h2
  exact zero_ne_one h2

theorem anti_mul {N : ℕ} {m : Fin N → ℤ} (hm : StrictAnti m) {k : ℕ} (hk : 1 ≤ k) :
    StrictAnti (fun j => m j * (k : ℤ)) := by
  intro a b hab
  have := hm hab
  show m b * (k : ℤ) < m a * (k : ℤ)
  exact mul_lt_mul_of_pos_right this (by exact_mod_cast hk)

end ArtinGaloisProofs.NewtonPowerSumBound
