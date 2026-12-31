import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.AdditiveFundamentalDomain
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

lemma conjFixedEntryEquiv_symm_val (g : GlobalChoices k) {N : ℕ} (u : ConjFixedAdelicUnipotent g N) (p : Tri N) : ((EPm g N).symm u p).1 = u.1.val p.1.1 p.1.2 := rfl

lemma conjFixedEntryEquiv_symm_mul (g : GlobalChoices k) {N : ℕ} (γ φ : ConjFixedAdelicUnipotent g N) (p : Tri N) :
    ((EPm g N).symm (γ * φ) p).1 =
      unitriangularMulEntry (fun q => ((EPm g N).symm γ q).1) (fun q => ((EPm g N).symm φ q).1) p := by
  have hγ := (EPm g N).apply_symm_apply γ
  have hφ := (EPm g N).apply_symm_apply φ
  rw [conjFixedEntryEquiv_symm_val]
  show (γ * φ).1.val p.1.1 p.1.2 = ((mT (fun q => ((EPm g N).symm γ q).1) * mT (fun q => ((EPm g N).symm φ q).1) :
    Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) p.1.1 p.1.2
  conv_lhs => rw [← hγ, ← hφ]
  rfl

def ConjFixedUnipotentDomain (g : GlobalChoices k) (N : ℕ) : Set (ConjFixedAdelicUnipotent g N) := (EPm g N).symm ⁻¹' Set.univ.pi fun _ => {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g}

lemma mem_UF_of_mem_GQ (g : GlobalChoices k) {N : ℕ} (u : ConjFixedAdelicUnipotent g N) (h : u.1 ∈ RationalGeneralLinear k N) : u.1 ∈ ConjFixedRationalUnipotent g N :=
  Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 u.2).1, h⟩, (Subgroup.mem_inf.1 u.2).2⟩

theorem fd_UP (g : GlobalChoices k) (N : ℕ) (μ : Measure (ConjFixedAdelicUnipotent g N)) :
    IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) (ConjFixedUnipotentDomain g N) μ := by
  refine IsFundamentalDomain.mk' ?_ fun φ => ?_
  · exact ((EPm g N).symm.measurable (MeasurableSet.univ_pi fun _ => meas_Dp g)).nullMeasurableSet
  · obtain ⟨γc, ⟨hγΛ, hγD⟩, huniq⟩ := exact_coord (ApR g) (conjFixedRationalPoints g) (fun a ha => ha.2) ⟨⟨0, map_zero _⟩, map_zero _⟩
      (ConjFixedFundamentalDomain g) (exact_p g) (fun p => ((EPm g N).symm φ p).1) fun p => ((EPm g N).symm φ p).2
    let γA : Tri N → ConjFixedAdeles g := fun p => ⟨γc p, (hγΛ p).2⟩
    have hGQ : (EPm g N γA).1 ∈ RationalGeneralLinear k N := uT_mem_GQ_of_rational γc fun p => (hγΛ p).1
    refine ⟨⟨EPm g N γA, Subgroup.mem_subgroupOf.2 (mem_UF_of_mem_GQ g _ hGQ)⟩, ?_, ?_⟩
    · show (EPm g N).symm (EPm g N γA * φ) ∈ Set.univ.pi fun _ => {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g}
      intro p _
      show ((EPm g N).symm (EPm g N γA * φ) p).1 ∈ ConjFixedFundamentalDomain g
      rw [conjFixedEntryEquiv_symm_mul, MeasurableEquiv.symm_apply_apply]
      exact hγD p
    · rintro ⟨γ', hγ'⟩ h
      have hUF : γ'.1 ∈ ConjFixedRationalUnipotent g N := Subgroup.mem_subgroupOf.1 hγ'
      have hq : (fun q => ((EPm g N).symm γ' q).1) = γc := by
        apply huniq
        refine ⟨fun p => ⟨entry_mem_kS_of_mem_GQ _ (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hUF).1).2 _ _, ((EPm g N).symm γ' p).2⟩,
          fun p => ?_⟩
        have := h p (Set.mem_univ _)
        show unitriangularMulEntry _ _ p ∈ _
        rw [← conjFixedEntryEquiv_symm_mul]; exact this
      apply Subtype.ext
      show γ' = EPm g N γA
      rw [← (EPm g N).apply_symm_apply γ']
      congr 1; funext p; apply Subtype.ext; exact congrFun hq p

theorem unipotentFundamentalDomainExists_holds : UnipotentFundamentalDomainExists := fun k _ _ g N e ν he hP => ⟨ConjFixedUnipotentDomain g N, fd_UP g N ν⟩
end ArtinGaloisProofs.OrbitalDecomposition
