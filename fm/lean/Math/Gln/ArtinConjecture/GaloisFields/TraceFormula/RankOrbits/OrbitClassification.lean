import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.LowerMinors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem rationalMatrix_mem_symmetricSpace_complexConj (g : GlobalChoices k) (s : g.RationalSymmetricSpaceModCenter N) : InSymmetricSpace (cmComplexConjugation k) (representativeRationalMatrix g s) := by
  have hs := s.out.2
  have hR := (MonoidHom.mem_range.mp s.out.1.2).choose_spec
  unfold representativeRationalMatrix
  set R := (MonoidHom.mem_range.mp s.out.1.2).choose
  refine Matrix.ext fun i j => ?_
  apply NumberField.AdeleRing.algebraMap_injective (𝓞 k) k
  have hv : ((s.out.1.1 * g.bar s.out.1.1 : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j =
      ((1 : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j := by rw [show s.out.1.1 * g.bar s.out.1.1 = 1 from hs]
  rw [← hR] at hv
  simp only [Units.val_mul, Matrix.mul_apply, GlobalChoices.bar, GeneralLinearGroup.map_apply, Units.val_one] at hv
  rw [Matrix.mul_apply, map_sum]
  convert hv using 2
  · rename_i l _
    simp only [bar, map_apply, map_mul, cmComplexConjugation]
    congr 1
    exact (g.hc.2 _).symm
  · simp [Matrix.one_apply]

theorem left_inverse_mul_mul_eq_one {u v u2 v2 : Matrix (Fin N) (Fin N) k} (hvu : v * u = 1) (hvu2 : v2 * u2 = 1) :
    v2 * v * (u * u2) = 1 := by
  calc v2 * v * (u * u2) = v2 * (v * u) * u2 := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hvu, Matrix.mul_one, hvu2]

theorem inOne_pull {M M' u v : Matrix (Fin N) (Fin N) k} {z : k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1)
    (hz : z * IsCMField.complexConj k z = 1) (h : v * M * conjMatrix₂ u = z • M') (h1 : InOne M') : InOne M := by
  obtain ⟨u2, v2, z2, hu2, hvu2, hz2, h2⟩ := h1
  exact ⟨u * u2, v2 * v, z * z2, ArtinGaloisProofs.ka1.unitri_mul hu hu2, left_inverse_mul_mul_eq_one hvu hvu2, norm_mul hz hz2, comp h h2⟩

theorem inUnipotentCentreOrbit_pull {r : ℕ} {M M' u v : Matrix (Fin N) (Fin N) k} {z : k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1)
    (hz : z * IsCMField.complexConj k z = 1) (h : v * M * conjMatrix₂ u = z • M') (h1 : InUnipotentCentreOrbit r M') : InUnipotentCentreOrbit r M := by
  obtain ⟨u2, v2, z2, a, hu2, hvu2, hz2, ha, h2⟩ := h1
  exact ⟨u * u2, v2 * v, z * z2, a, ArtinGaloisProofs.ka1.unitri_mul hu hu2, left_inverse_mul_mul_eq_one hvu hvu2, norm_mul hz hz2, ha, comp h h2⟩

theorem inR_push {r : ℕ} {M M' u v : Matrix (Fin N) (Fin N) k} {z : k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1)
    (hz : z * IsCMField.complexConj k z = 1) (h : v * M * conjMatrix₂ u = z • M') (h1 : InR r M) : InR r M' := by
  obtain ⟨h2, hr1, hne, hz0⟩ := h1
  refine ⟨h2, hr1, ?_, ?_⟩
  · intro h0
    apply hne
    rw [lowMinor_rel hu hvu h r _, h0, mul_zero]
  · intro r' hr' h'
    have := hz0 r' hr' h'
    rw [lowMinor_rel hu hvu h r' _] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (ne_zero_of_norm hz))

theorem inUnipotentCentreOrbit_inR {r : ℕ} {M : Matrix (Fin N) (Fin N) k} (hr1 : 1 ≤ r) (hN : 2 * r < N) (h1 : InUnipotentCentreOrbit r M) :
    InR r M ∧ ¬ InOne M := by
  obtain ⟨u, v, z, a, hu, hvu, hz, ha, h⟩ := h1
  have hne : lowMinor M r (by omega) ≠ 0 := by
    rw [lowMinor_rel hu hvu h r _]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_norm hz)) (lowMinor_sCirc_ne hN ha)
  refine ⟨⟨hN, hr1, hne, fun r' hr' h' => ?_⟩, ?_⟩
  · rw [lowMinor_rel hu hvu h r' _, lowMinor_sCirc_zero (cmComplexConjugation k) a hr' h', mul_zero]
  · rintro ⟨u2, v2, z2, hu2, hvu2, hz2, h2⟩
    apply hne
    rw [lowMinor_rel hu2 hvu2 h2 r _, lowMinor_one hr1 hN, mul_zero]

theorem noncontributing_of_orbit_condition (hK : RelevantOrbitClassification) {r : ℕ} {M : Matrix (Fin N) (Fin N) k} (hodd : Odd N) (hS : InSymmetricSpace (cmComplexConjugation k) M)
    (hR : InR r M) (hno : ¬ InOne M) (hns : ¬ InUnipotentCentreOrbit r M) : IsNonContributing M := by
  by_contra hn
  have hc : IsRelevantOrbit (cmComplexConjugation k) M := by
    intro u v z hu hvu hz h
    have : IsCMField.complexConj k (superdiagonalSum u) = superdiagonalSum u := by
      by_contra hne
      exact hn ⟨u, v, z, hu, hvu, hz, h, hne⟩
    exact ((cmComplexConjugation k).fix _).mp this
  obtain ⟨u, v, z, hu, hvu, hz, hor⟩ := hK _ _ (cmComplexConjugation k) N hodd two_ne_zero M hS hc
  rcases hor with h1 | ⟨r', hr1', hN', a, ha, h'⟩
  · exact hno ⟨u, v, z, hu, hvu, hz, h1⟩
  · rcases lt_trichotomy r r' with hlt | rfl | hgt
    · obtain ⟨hN, _, _, hz0⟩ := hR
      have := hz0 r' hlt hN'
      rw [lowMinor_rel hu hvu h' r' _] at this
      exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_norm hz)) (lowMinor_sCirc_ne hN' ha) this
    · exact hns ⟨u, v, z, a, hu, hvu, hz, ha, h'⟩
    · obtain ⟨hN, _, hne, _⟩ := hR
      apply hne
      rw [lowMinor_rel hu hvu h' r _, lowMinor_sCirc_zero (cmComplexConjugation k) a hgt hN, mul_zero]

end ArtinGaloisProofs.RankOrbits
