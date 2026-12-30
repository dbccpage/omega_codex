import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SphericalLine₂

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_entry_le_one_of_mem_integralGL₅ {u : x.G n} (hu : u ∈ RamanujanSelberg.KO x.v n) (i j : Fin n) : ‖u.val i j‖ ≤ 1 := by
  obtain ⟨M, rfl⟩ := hu
  exact Valued.toNormedField.norm_le_one_iff.2
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (M.val i j).2)

theorem compactSpace_integralGL₂ : CompactSpace (RamanujanSelberg.KO x.v n) :=
  isCompact_iff_compactSpace.1 (by rw [(RamanujanSelberg.hkL x.F n x.v).1]; exact SymplecticTransfer.integralGLSubgroup_compact)

instance integralSubgroup_borelSpace : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩

theorem avg_exists {K V : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [AddCommGroup V] [Module ℂ V] (f : K → V) (hf : IsLocallyConstant f) :
    ∃ y : V, ∀ L : V →ₗ[ℂ] ℂ, L y = ∫ u, L (f u) ∂μ := by
  set E := Submodule.span ℂ (Set.range f)
  haveI : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ hf.range_finite
  let b := Module.finBasis ℂ E
  let fE : K → E := fun u => ⟨f u, Submodule.subset_span ⟨u, rfl⟩⟩
  have hfE : IsLocallyConstant fE := by
    rw [IsLocallyConstant.iff_exists_open] at hf ⊢
    intro u
    obtain ⟨U, hU, hu, h⟩ := hf u
    exact ⟨U, hU, hu, fun u' hu' => Subtype.ext (h u' hu')⟩
  let F : K → (Fin (Module.finrank ℂ E) → ℂ) := fun u => b.equivFun (fE u)
  have hF : Continuous F := (hfE.comp (fun e => b.equivFun e)).continuous
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  refine ⟨((b.equivFun.symm (∫ u, F u ∂μ) : E) : V), fun L => ?_⟩
  let T : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (L ∘ₗ E.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have h1 := T.integral_comp_comm hFi
  have e : ∀ u, T (F u) = L (f u) := fun u => by simp [T, F, fE]
  simp only [e] at h1
  rw [h1]
  rfl

theorem isProbabilityMeasure_normalized_dk (D : LocalCorrespondence.Ms x) : IsProbabilityMeasure ((D.dk n Set.univ)⁻¹ • D.dk n) := by
  haveI := D.haarK n
  haveI : CompactSpace (RamanujanSelberg.KO x.v n) := compactSpace_integralGL₂
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (IsOpen.measure_pos (D.dk n) isOpen_univ Set.univ_nonempty).ne'
    (measure_ne_top _ _)

end ArtinGaloisProofs.SphericalLine₂
