import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.MirabolicFactorization
set_option autoImplicit false
open Matrix Topology
noncomputable section
open ArtinGaloisProofs.CompactMirabolicTopology

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.compactMirabolicDatumExists_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists
  intro x ψ hψ h1 d V hV hVc hVm
  obtain ⟨c, htriv, z0, hz0, hz1⟩ := SymplecticTransfer.exists_conductor (v := x.v) ψ hψ h1
  let _ : NormedAddCommGroup (Matrix (Fin (d+1)) (Fin (d+1)) x.K) := Matrix.normedAddCommGroup
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ (one_lt_residueCard₁₅ x))
  have hN : (1 : ℤ) ≤ N0 + |c| + 1 := by have := abs_nonneg c; omega
  have hNc : -((N0 : ℤ) + |c| + 1) ≤ c := by have := neg_abs_le c; omega
  have hK0 : 0 ≤ c + 2 * ((N0 : ℤ) + |c| + 1) := by have := neg_abs_le c; omega
  have hε : qq x ^ (-((N0 : ℤ) + |c| + 1)) < δ :=
    calc qq x ^ (-((N0 : ℤ) + |c| + 1)) ≤ qq x ^ (-(N0 : ℤ)) :=
          zpow_le_zpow_right₀ (one_lt_residueCard₁₅ x).le (by have := abs_nonneg c; omega)
      _ = (qq x)⁻¹ ^ N0 := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      _ < δ := hN0
  refine ⟨V0 x d _ (c + 2 * ((N0 : ℤ) + |c| + 1)), BoundedMirabolicSubgroup x d hN (c + 2 * ((N0 : ℤ) + |c| + 1)), superdiagonalCharacterValue ψ, ?_,
    v0_nhds _ _, v0_compact _ _, v0_mul hN _, isCompactMirabolicDatum_main ψ hψ hN rfl hK0 hNc htriv ⟨z0, hz0, hz1⟩, ?_⟩
  · intro A hA
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, Matrix.norm_lt_iff hδ]
    intro i j
    exact lt_of_le_of_lt (hA.2 i j) hε
  · have hinv : (fun g : x.G (d+1) => (superdiagonalCharacterValue ψ g)⁻¹) = superdiagonalCharacterValue ψ⁻¹ := by
      funext g; simp [genericCharacter_eq, AddChar.map_neg_eq_inv]
    have hc' : Continuous (ψ⁻¹ : AddChar x.K Circle) := by
      have : (⇑(ψ⁻¹ : AddChar x.K Circle)) = fun z => ψ (-z) := by funext z; simp
      rw [this]; exact hψ.comp continuous_neg
    rw [hinv]
    exact isCompactMirabolicDatum_main ψ⁻¹ hc' hN rfl hK0 hNc (fun z hz => by simpa using htriv (-z) (by rwa [norm_neg])) ⟨-z0, by rwa [norm_neg], by simpa using hz1⟩
