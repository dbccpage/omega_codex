import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.CayleyIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {N : ℕ}

theorem continuous_unitriangularOfEntries : Continuous fun E : QL.Tri N → K => UnitriangularOfEntries₂ (fun i j h => E ⟨(i, j), h⟩) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [UnitriangularOfEntries₂, of_apply]
  split_ifs with h1 h2
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_strictUpper_comp (f : (QL.Tri N → K) → QL.Tri N → K) (hf : Continuous f) :
    Continuous fun E : QL.Tri N → K => SU (fun i j h => f E ⟨(i, j), h⟩) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [SU, of_apply]
  split_ifs with h1
  · exact (continuous_apply _).comp hf
  · exact continuous_const

theorem continuous_inv_unitriangularOfEntries : Continuous fun E : QL.Tri N → K => (UnitriangularOfEntries₂ (fun i j h => E ⟨(i, j), h⟩))⁻¹ := by
  have : (fun E : QL.Tri N → K => (UnitriangularOfEntries₂ (fun i j h => E ⟨(i, j), h⟩))⁻¹) =
      fun E => ∑ m ∈ Finset.range N, SU (fun i j h => -E ⟨(i, j), h⟩) ^ m := by
    funext E; rw [inv_unitriangularOfEntries_eq_neumannSeriesInverse]; rfl
  rw [this]
  exact continuous_finset_sum _ fun m _ => (continuous_strictUpper_comp (fun E => -E) continuous_neg).pow m

theorem isUnit_det_unitriangularOfEntries (E : ∀ i j : Fin N, i < j → K) : IsUnit (UnitriangularOfEntries₂ E).det := by rw [det_unitriangularOfEntries]; exact isUnit_one

theorem UT_mul_inv_self (E : ∀ i j : Fin N, i < j → K) : UnitriangularOfEntries₂ E * (UnitriangularOfEntries₂ E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_unitriangularOfEntries E)
theorem UT_inv_mul_self (E : ∀ i j : Fin N, i < j → K) : (UnitriangularOfEntries₂ E)⁻¹ * UnitriangularOfEntries₂ E = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_unitriangularOfEntries E)

theorem cont_split_phi (Φ : Matrix (Fin N) (Fin N) K → ℂ) (V : Set (Matrix (Fin N) (Fin N) K))
    (hV : V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) K))
    (hΦ : ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det → Φ (g₁⁻¹ * s * g₂) = Φ s) :
    Continuous fun y : QL.Tri N → K => Φ ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) := by
  refine continuous_iff_continuousAt.mpr fun y0 => ?_
  let g₁ : (QL.Tri N → K) → Matrix (Fin N) (Fin N) K := fun y => (QL.uT0 y0)⁻¹ * QL.uT0 y
  let g₂ : (QL.Tri N → K) → Matrix (Fin N) (Fin N) K := fun y => (QL.uT0 (-y0))⁻¹ * QL.uT0 (-y)
  have c1 : Continuous g₁ := continuous_const.matrix_mul continuous_unitriangularOfEntries
  have c2 : Continuous g₂ := continuous_const.matrix_mul (continuous_unitriangularOfEntries.comp continuous_neg)
  have e1 : g₁ y0 = 1 := UT_inv_mul_self _
  have e2 : g₂ y0 = 1 := UT_inv_mul_self _
  have t1 : ∀ᶠ y in 𝓝 y0, g₁ y ∈ V := c1.continuousAt.preimage_mem_nhds (by rw [e1]; exact hV)
  have t2 : ∀ᶠ y in 𝓝 y0, g₂ y ∈ V := c2.continuousAt.preimage_mem_nhds (by rw [e2]; exact hV)
  refine (continuousAt_const (y := Φ ((QL.uT0 y0)⁻¹ * QL.uT0 (-y0)))).congr ?_
  filter_upwards [t1, t2] with y h1 h2
  have u1 : IsUnit (g₁ y).det := by
    simp only [g₁]; rw [det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ (isUnit_det_unitriangularOfEntries _)).mul (isUnit_det_unitriangularOfEntries _)
  have u2 : IsUnit (g₂ y).det := by
    simp only [g₂]; rw [det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ (isUnit_det_unitriangularOfEntries _)).mul (isUnit_det_unitriangularOfEntries _)
  rw [← hΦ _ _ _ h1 h2 u1 u2]
  congr 1
  simp only [g₁, g₂]
  have a1 : QL.uT0 y0 * (QL.uT0 y0)⁻¹ = 1 := UT_mul_inv_self (fun i j hh => y0 ⟨(i, j), hh⟩)
  have a2 : QL.uT0 (-y0) * (QL.uT0 (-y0))⁻¹ = 1 := UT_mul_inv_self (fun i j hh => (-y0) ⟨(i, j), hh⟩)
  have a3 : (QL.uT0 y0)⁻¹⁻¹ = QL.uT0 y0 :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_unitriangularOfEntries (fun i j hh => y0 ⟨(i, j), hh⟩))
  rw [Matrix.mul_inv_rev, a3]
  calc _ = (QL.uT0 y)⁻¹ * (QL.uT0 y0 * (QL.uT0 y0)⁻¹) * (QL.uT0 (-y0) * (QL.uT0 (-y0))⁻¹) * QL.uT0 (-y) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [a1, a2, Matrix.mul_one, Matrix.mul_one]

theorem cont_superdiagonalEntrySum {A : Type} [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] :
    Continuous fun y : QL.Tri N → A => superdiagonalEntrySum y := by
  unfold superdiagonalEntrySum
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem cont_inert_phi {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (V : Set (Matrix (Fin N) (Fin N) Q.x.K))
    (hV : V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) Q.x.K)) (hΦ : ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s) :
    Continuous fun b : QL.Tri N → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * (1 : Q.x.G N).val)) := by
  have hp : ∀ b : QL.Tri N → Q.y.K, Q.unipotentQuotientRepresentative b = UnitriangularOfEntries₂ fun i j hh => Q.δv * Q.e.f (b ⟨(i, j), hh⟩) := fun b => rfl
  have cpU : Continuous fun b : QL.Tri N → Q.y.K => Q.unipotentQuotientRepresentative b := by
    have : (fun b : QL.Tri N → Q.y.K => Q.unipotentQuotientRepresentative b) =
        (fun E : QL.Tri N → Q.x.K => UnitriangularOfEntries₂ fun i j hh => E ⟨(i, j), hh⟩) ∘ fun b p => Q.δv * Q.e.f (b p) := rfl
    rw [this]
    exact continuous_unitriangularOfEntries.comp (continuous_pi fun p => continuous_const.mul (Q.e.cont.comp (continuous_apply p)))
  refine continuous_iff_continuousAt.mpr fun b0 => ?_
  let gg : (QL.Tri N → Q.y.K) → Matrix (Fin N) (Fin N) Q.x.K := fun b => (Q.unipotentQuotientRepresentative b0)⁻¹ * Q.unipotentQuotientRepresentative b
  have c1 : Continuous gg := continuous_const.matrix_mul cpU
  have e1 : gg b0 = 1 := by simp only [gg]; rw [hp]; exact UT_inv_mul_self _
  have t1 : ∀ᶠ b in 𝓝 b0, gg b ∈ V := c1.continuousAt.preimage_mem_nhds (by rw [e1]; exact hV)
  refine (continuousAt_const (y := Φ (Q.act 1 (Q.unipotentQuotientRepresentative b0 * (1 : Q.x.G N).val)))).congr ?_
  filter_upwards [t1] with b h1
  rw [← hΦ _ _ h1]
  congr 1
  simp only [gg, QL.act, QL.entrywiseConjugate, Units.val_one, Matrix.mul_one]
  have a1 : Q.unipotentQuotientRepresentative b0 * (Q.unipotentQuotientRepresentative b0)⁻¹ = 1 := by rw [hp]; exact UT_mul_inv_self _
  have a3 : (Q.unipotentQuotientRepresentative b0)⁻¹⁻¹ = Q.unipotentQuotientRepresentative b0 := by rw [hp]; exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_unitriangularOfEntries _)
  have a4 : (Q.unipotentQuotientRepresentative b0).map Q.σ * ((Q.unipotentQuotientRepresentative b0)⁻¹).map Q.σ = 1 := by
    rw [← Matrix.map_mul, a1, Matrix.map_one _ (map_zero Q.σ) (map_one Q.σ)]
  rw [Matrix.mul_inv_rev, a3, Matrix.map_mul]
  calc _ = (Q.unipotentQuotientRepresentative b)⁻¹ * (Q.unipotentQuotientRepresentative b0 * (Q.unipotentQuotientRepresentative b0)⁻¹) * ((Q.unipotentQuotientRepresentative b0).map Q.σ * ((Q.unipotentQuotientRepresentative b0)⁻¹).map Q.σ) *
        (Q.unipotentQuotientRepresentative b).map Q.σ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [a1, a4, Matrix.mul_one, Matrix.mul_one]

end ArtinGaloisProofs.LocalOrbitalIntegrals
