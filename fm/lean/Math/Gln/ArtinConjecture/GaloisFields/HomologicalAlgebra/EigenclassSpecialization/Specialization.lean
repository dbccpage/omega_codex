import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.GenericFibre
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.DominatingValuationRing
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.Coordinates
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.OverValuationRing
set_option autoImplicit false
open Matrix
noncomputable section

open ArtinGaloisProofs.CommutingStableLattice in
theorem ArtinGalois.EigenclassGenericFibre.spec_holds : ArtinGalois.EigenclassGenericFibre.Spec := by
  unfold ArtinGalois.EigenclassGenericFibre.Spec
  intro Λ Ω _ _ _ x r0 r1 r2 D0 D1 κ T μ N σ h01 hT hN0 _ hcomm hgen hNK _ hσ
  obtain ⟨V, hV, L, _, ι, ρ, hρ⟩ := exists_common Λ Ω x
  letI : Algebra Ω L := ι.toAlgebra
  let b := Module.Basis.ofVectorSpace Ω L
  set y : Λ →+* L := ι.comp x with hy
  have hmapy : ∀ {m m' : ℕ} (X : Matrix (Fin m') (Fin m) Λ), X.map y = (X.map x).map (algebraMap Ω L) := by
    intro m m' X
    rw [Matrix.map_map]
    rfl
  have hcommL : ∀ k l v, D1.map y *ᵥ v = 0 →
      (T k * T l - T l * T k).map y *ᵥ v ∈ LinearMap.range (D0.map y).mulVecLin := by
    intro k l v hv
    rw [hmapy, hmapy]
    refine mem_range_map_of_crd_mem_range b _ _ fun j => ?_
    rw [coordinate_mulVec]
    apply hcomm k l
    rw [← coordinate_mulVec, ← hmapy, hv, coordinate_zero]
  have hσL : ∀ v ∈ CEs y D0 D1 T μ, N.map y *ᵥ v - ι σ • v ∈ LinearMap.range (D0.map y).mulVecLin := by
    intro v hv
    have hvj : ∀ j, basisCoordinateVector b j v ∈ ArtinGalois.GeneralizedEigenclassMatrices.GeneralizedEigencycles x D0 D1 T μ := by
      intro j
      refine ⟨?_, fun k => ?_⟩
      · rw [← coordinate_mulVec, ← hmapy, hv.1, coordinate_zero]
      · obtain ⟨m, hm⟩ := hv.2 k
        refine ⟨m, ?_⟩
        have e : ((T k).map y - y (μ k) • (1 : Matrix (Fin r1) (Fin r1) L)) ^ m =
            (((T k).map x - x (μ k) • (1 : Matrix (Fin r1) (Fin r1) Ω)) ^ m).map (algebraMap Ω L) := by
          rw [← map_shift, ← map_shift, ← map_pow', ← map_pow', hmapy]
        rw [← coordinate_mulVec, ← e]
        rw [hmapy] at hm
        exact crd_mem_range_of_mem_range_map b _ _ hm j
    rw [hmapy, hmapy]
    refine mem_range_map_of_crd_mem_range b _ _ fun j => ?_
    rw [coordinate_sub, coordinate_mulVec, show ι σ = algebraMap Ω L σ from rfl, coordinate_smul]
    exact hσ _ (hvj j)
  have h0 := eigenclass_specialization_over_valuationRing y V hV ρ (fun a => hρ a) D0 D1 T μ N (ι σ) h01 hT hN0 hcommL hgen hNK hσL
  exact (map_eq_zero_iff ι ι.injective).mp h0
