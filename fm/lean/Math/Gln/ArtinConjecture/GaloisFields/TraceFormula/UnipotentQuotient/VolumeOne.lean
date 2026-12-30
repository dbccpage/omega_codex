import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.ExactFundamentalDomain
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

def kS (k : Fld) [NumberField k] [IsCMField k] : Set (RamanujanSelberg.Ad k) := Set.range (algebraMap k (RamanujanSelberg.Ad k))

lemma exact_k (s : RamanujanSelberg.Ad k) : ∃! a, a ∈ kS k ∧ a + s ∈ (GT.San.D0 k : Set (RamanujanSelberg.Ad k)) := by
  obtain ⟨c, hc⟩ := GT.San.exists_rep s
  refine ⟨_, ⟨⟨c, rfl⟩, hc⟩, ?_⟩
  rintro _ ⟨⟨c', rfl⟩, hc'⟩
  rw [GT.San.rep_unique hc' hc]

lemma uT_mem_GQ_of_rational {N : ℕ} (γ : Tri N → RamanujanSelberg.Ad k) (hγ : ∀ p, γ p ∈ kS k) : uT γ ∈ RationalGeneralLinear k N := by
  let γ0 : Tri N → k := fun p => (hγ p).choose
  have h0 : ∀ p, algebraMap k (RamanujanSelberg.Ad k) (γ0 p) = γ p := fun p => (hγ p).choose_spec
  refine ⟨uT γ0, ?_⟩
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, uT_val_eq_mT, mT, of_apply]
  split_ifs <;> simp [h0]

lemma entry_mem_kS_of_mem_GQ {N : ℕ} (γ : RamanujanSelberg.G k N) (h : γ ∈ RationalGeneralLinear k N) (i j : Fin N) : γ.val i j ∈ kS k := by
  obtain ⟨γ0, rfl⟩ := h
  exact ⟨γ0.val i j, by simp [Matrix.GeneralLinearGroup.map_apply]⟩

def UnipotentFundamentalDomain (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : Set (AdelicUpperUnipotent k N) :=
  (UnipotentEntryMeasurableEquiv k N).symm ⁻¹' Set.univ.pi fun _ => (GT.San.D0 k : Set (RamanujanSelberg.Ad k))

lemma EM_symm_mul {N : ℕ} (γ u : AdelicUpperUnipotent k N) (p : Tri N) :
    (UnipotentEntryMeasurableEquiv k N).symm (γ * u) p = unitriangularMulEntry ((UnipotentEntryMeasurableEquiv k N).symm γ) ((UnipotentEntryMeasurableEquiv k N).symm u) p := by
  have hγ := (UnipotentEntryMeasurableEquiv k N).apply_symm_apply γ
  have hu := (UnipotentEntryMeasurableEquiv k N).apply_symm_apply u
  show (γ * u).1.val p.1.1 p.1.2 = (mT ((UnipotentEntryMeasurableEquiv k N).symm γ) * mT ((UnipotentEntryMeasurableEquiv k N).symm u)) p.1.1 p.1.2
  conv_lhs => rw [← hγ, ← hu]
  rfl

theorem isFundamentalDomain_unipotentFundamentalDomain (N : ℕ) (μ : Measure (AdelicUpperUnipotent k N)) :
    IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (UnipotentFundamentalDomain k N) μ := by
  refine IsFundamentalDomain.mk' ?_ fun u => ?_
  · exact ((UnipotentEntryMeasurableEquiv k N).symm.measurable (MeasurableSet.univ_pi fun _ => GT.San.D0_meas)).nullMeasurableSet
  · obtain ⟨γc, ⟨hγΛ, hγD⟩, huniq⟩ := exact_coord (⊤ : Subring (RamanujanSelberg.Ad k)) (kS k) (fun _ _ => trivial) ⟨0, map_zero _⟩
      (GT.San.D0 k) (fun s _ => exact_k s) ((UnipotentEntryMeasurableEquiv k N).symm u) fun _ => trivial
    have hmem : UnipotentEntryMeasurableEquiv k N γc ∈ (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N) := uT_mem_GQ_of_rational γc hγΛ
    refine ⟨⟨UnipotentEntryMeasurableEquiv k N γc, hmem⟩, ?_, ?_⟩
    · show (UnipotentEntryMeasurableEquiv k N).symm (UnipotentEntryMeasurableEquiv k N γc * u) ∈ Set.univ.pi fun _ => (GT.San.D0 k : Set (RamanujanSelberg.Ad k))
      intro p _
      rw [EM_symm_mul, MeasurableEquiv.symm_apply_apply]
      exact hγD p
    · rintro ⟨γ', hγ'⟩ h
      have h' : (UnipotentEntryMeasurableEquiv k N).symm γ' = γc := by
        apply huniq
        refine ⟨fun p => entry_mem_kS_of_mem_GQ _ hγ' _ _, fun p => ?_⟩
        have := h p (Set.mem_univ _)
        show unitriangularMulEntry _ _ p ∈ _
        rw [← EM_symm_mul]; exact this
      apply Subtype.ext
      show γ' = UnipotentEntryMeasurableEquiv k N γc
      rw [← h', MeasurableEquiv.apply_symm_apply]

lemma count_k : Countable (kS k) := Set.countable_range _ |>.to_subtype

theorem mu_D0 (g : GlobalChoices k) : g.μ (GT.San.D0 k) = 1 := by
  obtain ⟨D, hD, hD1⟩ := g.hμ.2
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  have hcount : Countable (kA k) := by
    have : Countable k := inferInstance
    exact Function.Surjective.countable (f := fun c : k => (⟨algebraMap k _ c, c, rfl⟩ : kA k))
      fun ⟨_, c, rfl⟩ => ⟨c, rfl⟩
  have hfd : IsAddFundamentalDomain (kA k) (GT.San.D0 k) g.μ := by
    refine IsAddFundamentalDomain.mk' GT.San.D0_meas.nullMeasurableSet fun x => ?_
    obtain ⟨a, ⟨⟨c, rfl⟩, ha⟩, hu⟩ := exact_k x
    refine ⟨⟨_, c, rfl⟩, ha, ?_⟩
    rintro ⟨_, c', rfl⟩ h
    have := hu _ ⟨⟨c', rfl⟩, h⟩
    exact Subtype.ext this
  rw [hfd.measure_eq hD, hD1]

theorem unipotentHaar_eq_entryMeasure (g : GlobalChoices k) (N : ℕ) : (g.Z N).μU = mU k N g.μ := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  obtain ⟨c, hc⟩ := exists_unipotentHaar_eq_smul_entryMeasure g N g.μ
  have := (g.Z N).hU
  have := ArtinGaloisProofs.OrbitalDecomposition.countable_rational_unipotent (k := k) N
  have hinv' := smulInv N (g.Z N).μU ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))
  have h1 : (g.Z N).μU (UnipotentFundamentalDomain k N) = 1 := by
    rw [(isFundamentalDomain_unipotentFundamentalDomain N (g.Z N).μU).measure_eq (g.Z N).fdU, (g.Z N).one]
  have h2 : mU k N g.μ (UnipotentFundamentalDomain k N) = 1 := by
    unfold mU UnipotentFundamentalDomain
    rw [MeasurableEquiv.map_apply]
    have e : (UnipotentEntryMeasurableEquiv k N) ⁻¹' ((UnipotentEntryMeasurableEquiv k N).symm ⁻¹' Set.univ.pi fun _ => (GT.San.D0 k : Set (RamanujanSelberg.Ad k))) =
        Set.univ.pi fun _ => (GT.San.D0 k : Set (RamanujanSelberg.Ad k)) := by ext x; simp
    rw [e, Measure.pi_pi]
    simp [mu_D0 g]
  have hc1 : c = 1 := by
    rw [hc, Measure.smul_apply, h2] at h1
    simpa using h1
  rw [hc, hc1, one_smul]
end ArtinGaloisProofs.OrbitalDecomposition
