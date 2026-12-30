import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanConductor.WeightBound
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.L4.xArchPoly_holds : ArtinGalois.AutomorphicHeckeAnalysis.L4.XArchPoly := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.XArchPoly ArtinGalois.AutomorphicHeckeAnalysis.L4.ArchPoly
  intro hT k _ _ r
  obtain ⟨Kx, C1, hC1, h1⟩ := ArtinGaloisProofs.ArchimedeanPolynomial.part1 hT k r
  obtain ⟨C2, ls, hC2, h2⟩ := ArtinGaloisProofs.ArchimedeanPolynomial.part2 (k := k) hT r
  refine ⟨Kx, max C1 C2, ls, ?_, ?_⟩
  · intro k' L K _ _ hS T Sg x S s hX hs
    refine (h1 k' L K hS T Sg x S s hX hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hA1 : 1 ≤ ArtinGalois.AutomorphicHeckeAnalysis.L4.isobaricArchimedeanConductor S :=
      ArtinGaloisProofs.ArchimedeanPolynomial.one_le_fprod _ (fun i => ArtinGaloisProofs.ArchimedeanPolynomial.Aof (S.f i))
        (fun i => ArtinGaloisProofs.ArchimedeanPolynomial.one_le_Aof (S.f i))
    have hA : 0 ≤ ArtinGalois.AutomorphicHeckeAnalysis.L4.isobaricArchimedeanConductor S ^ ((Kx : ℝ) * s) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (le_max_left _ _) (by linarith)) hA
  · intro S hS
    refine (h2 S hS).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (List.sum_nonneg ?_))
    intro y hy
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    exact norm_nonneg _
