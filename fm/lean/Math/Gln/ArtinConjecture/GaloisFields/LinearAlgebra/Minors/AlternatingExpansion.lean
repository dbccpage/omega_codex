import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.HermitianBasis
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
namespace ArtinGaloisProofs.linalgp
open Matrix ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] {k : ℕ}

theorem xDet_minor (P : Finset (xIx D j)) (hP : P.card = k) (X : Fin k → ComplexLieAlgebraCoordinates D) :
    xDet D j P hP X = minor P hP (fun m => prL D j (X m)) := (minor_apply P hP _).symm

theorem omega_exp {W : Type} [AddCommGroup W] [Module ℂ W] (ω : ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] W)
    (hω : ∀ X : Fin k → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) (X : Fin k → ComplexLieAlgebraCoordinates D) :
    ω X = ω (fun m => oddBasisCombination D j (prL D j (X m))) := by
  let r : Fin k → ComplexLieAlgebraCoordinates D := fun m => X m - oddBasisCombination D j (prL D j (X m))
  let a : Fin k → ComplexLieAlgebraCoordinates D := fun m => oddBasisCombination D j (prL D j (X m))
  have hX : X = a + r := by funext m; simp [r, a]
  conv_lhs => rw [hX]
  show ω.toMultilinearMap (a + r) = ω.toMultilinearMap a
  rw [MultilinearMap.map_add_univ, Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
  · rw [Finset.piecewise_univ]
  · intro s _ hs
    obtain ⟨m, hm⟩ : ∃ m, m ∉ s := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hs (Finset.eq_univ_iff_forall.2 hc)
    refine hω _ ⟨m, fun ι => ?_⟩
    rw [Finset.piecewise_eq_of_notMem _ _ _ hm]
    exact rest_even D j (X m) ι
  · simp

end ArtinGaloisProofs.linalgp

open ArtinGaloisProofs.linalgp in
theorem ArtinGalois.HarmonicFormComparison.linAlgP_holds : ArtinGalois.HarmonicFormComparison.LinAlgP := by
  unfold ArtinGalois.HarmonicFormComparison.LinAlgP
  intro B D j _ k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ ω hω X
    rw [omega_exp D j ω hω X]
    have h := exp_apply (ω.compLinearMap (oddBasisCombination D j)) (fun m => prL D j (X m))
    simp only [AlternatingMap.compLinearMap_apply, oddBasisCombination_basisVector] at h
    rw [h]
    refine Finset.sum_congr ?_ fun P _ => ?_
    · ext; simp
    · rw [xDet_minor]
  · intro P hP
    exact ⟨(minor P hP).compLinearMap (prL D j), fun X => (xDet_minor D j P hP X).symm⟩
  · intro P hP X ⟨m, hm⟩
    rw [xDet_minor]
    exact (minor P hP).map_coord_zero m (oddProjection_eq_zero_of_even D j (X m) hm)
  · intro P hP Q hQ
    rw [xDet_minor]
    simp only [prL_xE]
    rw [minor_basisVector]
    congr
  · intro κ hk
    refine ⟨mem_chartSymmetricPair_of_inUnitaryCompactSubgroup D j κ hk, fun P hP X => ?_⟩
    rw [xDet_minor]
    simp only [oddProjection_ad D j κ hk]
    rw [minor_mulVec]
    refine Finset.sum_congr ?_ fun Q _ => ?_
    · ext; simp
    · rw [xDet_minor, Lam_cast]
  · intro v Q hQ
    exact eps_sum v Q hQ
