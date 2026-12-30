import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.FixedAdeleVolume
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

lemma exists_transversalMeasure_eq_one (g : GlobalChoices k) (N : ℕ) : ∃ B, μY g N 0 B = 1 := by
  obtain ⟨Dm, -, hDm1⟩ := g.hμm.2
  refine ⟨(Set.univ.pi fun _ : QL.InertMiddleCoordinates N 0 => Dm) ×ˢ (Set.univ : Set (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)), ?_⟩
  unfold μY
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_of_empty _ (fun _ => (0 : RamanujanSelberg.Ad k))]
  simp [hDm1]

lemma cancel_Y (g : GlobalChoices k) (N : ℕ) (ν₁ ν₂ : Measure (ConjFixedAdelicUnipotent g N)) [SigmaFinite (μY g N 0)]
    (h : ν₁.prod (μY g N 0) = ν₂.prod (μY g N 0)) : ν₁ = ν₂ := by
  obtain ⟨B, hB⟩ := exists_transversalMeasure_eq_one g N
  ext A hA
  have e := congrArg (fun ρ : Measure (ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) => ρ (A ×ˢ B)) h
  simp only [Measure.prod_prod, hB, mul_one] at e
  exact e

lemma UP_meas_mul (g : GlobalChoices k) (N : ℕ) (γ : ConjFixedAdelicUnipotent g N) : Measurable fun x : ConjFixedAdelicUnipotent g N => γ * x := by
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  exact (continuous_const.mul continuous_id).measurable

lemma inv_nu (g : GlobalChoices k) (N : ℕ) (e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N) (he : IsCoord g N e) (ν : Measure (ConjFixedAdelicUnipotent g N))
    (hP : IsSigmaFiniteHaarProduct g N e ν) (γ : ConjFixedAdelicUnipotent g N) : ν.map (fun x => γ * x) = ν := by
  obtain ⟨hν, hY, hμ⟩ := hP
  have := (g.Z N).hU
  have hm := UP_meas_mul g N γ
  have : SigmaFinite (ν.map fun x => γ * x) := (MeasurableEquiv.mulLeft γ).sigmaFinite_map
  apply cancel_Y g N
  have key : e ∘ Prod.map (fun x => γ * x) id = (fun u => (⟨γ.1, (Subgroup.mem_inf.1 γ.2).1⟩ : AdelicUpperUnipotent k N) * u) ∘ e := by
    funext p; exact coord_mul g he γ p
  have h1 : ((ν.map fun x => γ * x).prod (μY g N 0)).map e = (ν.prod (μY g N 0)).map e := by
    have h0 := @Measure.map_prod_map _ _ _ (_) (_) (_) _ (_) _ _ ν (μY g N 0)
      (@instSFiniteOfSigmaFinite _ (_) _ hν) (@instSFiniteOfSigmaFinite _ (_) _ hY) hm measurable_id
    rw [Measure.map_id (μ := μY g N 0)] at h0
    refine (congrArg (Measure.map e) h0).trans ?_
    refine (Measure.map_map e.measurable (hm.prodMap measurable_id)).trans ?_
    refine (congrArg (fun F => Measure.map F (ν.prod (μY g N 0))) key).trans ?_
    refine (Measure.map_map (μ := ν.prod (μY g N 0)) (measurable_const_mul
      (⟨γ.1, (Subgroup.mem_inf.1 γ.2).1⟩ : AdelicUpperUnipotent k N)) e.measurable).symm.trans ?_
    rw [← hμ]
    exact map_mul_left_eq_self _ _
  have h2 := congrArg (Measure.map e.symm) h1
  simpa only [MeasurableEquiv.map_symm_map] using h2

theorem unipotentQuotientVolumeOne_holds : UnipotentQuotientVolumeOne := by
  intro k _ _ g N e ν D he hP hD
  obtain ⟨μp, hp, hsplit⟩ := split_meas g
  have hform := prod_form g N e he μp hsplit
  obtain ⟨hν, hY, hμ⟩ := hP
  have : LocallyCompactSpace (ConjFixedAdeles g) := lcAp g
  have : SigmaCompactSpace (ConjFixedAdeles g) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μp := inferInstance
  have : SigmaFinite ((Measure.pi fun _ : Tri N => μp).map (EPm g N)) := (EPm g N).sigmaFinite_map
  have hνeq : ν = (Measure.pi fun _ : Tri N => μp).map (EPm g N) := by
    apply cancel_Y g N
    have h2 := congrArg (Measure.map e.symm) (hμ.symm.trans hform)
    simpa only [MeasurableEquiv.map_symm_map] using h2
  have hinv : SMulInvariantMeasure ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) (ConjFixedAdelicUnipotent g N) ν := by
    refine ⟨fun c s hs => ?_⟩
    have := inv_nu g N e he ν ⟨hν, hY, hμ⟩ c.1
    show ν ((fun x => c.1 * x) ⁻¹' s) = ν s
    rw [← Measure.map_apply (UP_meas_mul g N c.1) hs, this]
  have hcount : Countable ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) := by
    have := countable_unipotentRational (k := k) g N
    refine Function.Injective.countable (f := fun c : (ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N) =>
      (⟨⟨c.1.1, (Subgroup.mem_inf.1 c.1.2).1⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 c.2)⟩ :
        (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N))) ?_
    intro a b hab
    have := congrArg (fun x : (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N) => x.1.1) hab
    exact Subtype.ext (Subtype.ext this)
  rw [hD.measure_eq (fd_UP g N ν), hνeq, ConjFixedUnipotentDomain, MeasurableEquiv.map_apply]
  have e2 : (EPm g N) ⁻¹' ((EPm g N).symm ⁻¹' Set.univ.pi fun _ => {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g}) =
      Set.univ.pi fun _ => {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g} := by ext x; simp
  rw [e2, Measure.pi_pi]
  simp [mu_Dp g μp hsplit]
end ArtinGaloisProofs.OrbitalDecomposition
