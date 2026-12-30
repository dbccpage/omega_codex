import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.HermitianCongruenceDeterminant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem cpow_eq (r : ℝ) (n : ℕ) : ((r : ℂ) ^ 2) ^ ((n : ℂ) / 2) = ((|r| ^ n : ℝ) : ℂ) := by
  have h1 : ((r : ℂ) ^ 2) = ((|r| ^ (2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_two, sq_abs]; push_cast; ring
  have h2 : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow (Real.rpow_nonneg (abs_nonneg r) _), ← Real.rpow_mul (abs_nonneg r)]
  congr 1
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem congruenceActionLinearMap_eq_pi (g : GL (Fin N) K) :
    congruenceActionLinearMap X g = LinearMap.pi (fun σ : X.Φ => (HermitianCongruenceLinearMap (g.val.map σ.1)).comp (LinearMap.proj σ)) := by
  apply LinearMap.ext
  intro x
  funext σ
  rfl

theorem det_congruenceActionLinearMap (g : GL (Fin N) K) :
    LinearMap.det (congruenceActionLinearMap X g) = (∏ σ : X.Φ, Complex.normSq (σ.1 g.val.det)) ^ N := by
  rw [congruenceActionLinearMap_eq_pi, LinearMap.det_pi, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ => ?_
  change hermitianCongruenceDet _ = _
  rw [hermitianCongruenceDet_eq]
  congr 2
  have := RingHom.map_det σ.1 g.val
  simpa [RingHom.mapMatrix_apply] using this.symm

end

theorem detAct_holds : DetAct := by
  intro K _ _ N X g
  rw [det_congruenceActionLinearMap, inf_part, InfinitePlace.prod_eq_abs_norm]
  have e : (((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℚ) : ℂ) = (((Algebra.norm ℚ g.val.det : ℚ) : ℝ) : ℂ) ^ 2 := by
    push_cast; rfl
  rw [show (((Algebra.norm ℚ g.val.det : ℚ) : ℂ) ^ 2) = (((Algebra.norm ℚ g.val.det : ℚ) : ℝ) : ℂ) ^ 2 by
    push_cast; rfl, cpow_eq]
  push_cast
  rfl

theorem stokes_quotient_of_compact_support (hC : Cpt) : StY := stokes_quotient_of_det_act detAct_holds hC

end ArtinGaloisProofs.SlabStokes
