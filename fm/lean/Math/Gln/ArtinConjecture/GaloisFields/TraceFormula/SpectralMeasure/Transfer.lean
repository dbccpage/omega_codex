import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.ConfigurationMass
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.AsaiFamilyMasses ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs

theorem ind_meas {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (RamanujanSelberg.Pl k)}
    (hAm : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)))
    {m : ℕ} (π : Fin m → Form k) : MeasurableSet {x : ArtinGalois.Pair.Dat k | IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π)} := by
  by_cases hu : IsUnramifiedConfiguration Sg π
  · have h := hAm _ (isUnramifiedConfiguration_rep π hu)
    rw [← range_rep] at h
    have he : {x : ArtinGalois.Pair.Dat k | IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π)} = Set.range (configurationDatum Sg π) := by
      ext x; simp only [Set.mem_setOf_eq, hu, true_and]
    rw [he]; exact h
  · have he : {x : ArtinGalois.Pair.Dat k | IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π)} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, hu, false_and, Set.mem_empty_iff_false]
    rw [he]; exact MeasurableSet.empty

set_option maxHeartbeats 800000 in
theorem xfer_of_xFib_xCov_xCnt_borelSectionOrbits (hFib : ConfigurationStrongMultiplicityOne) (hCov : SumDatumIsConfigurationDatum) (hCnt : CountableNormalisedCuspForms) (hBor : BorelSectionOrbits) (hTN : ArtinGalois.PW.TwNorm)
    (hFO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) : SliceMeasureToConfigurations := by
  intro hT hNP k _ _ r Z Sg w ν d hr hU hSM
  obtain ⟨hfin, hd, hd1, hae, -⟩ := hSM
  have hcnt : Countable (Form k) := hCnt hT k
  have hpl : Countable (RamanujanSelberg.Pl k) := countable_finitePlaces k
  have hF : ConfigurationMultiplicityOneOff Sg := fun π π' t t' h1 h2 h3 => hFib hT hNP hFO k Sg _ _ π π' t t' h1 h2 h3
  have hsx : ∀ (m : ℕ) (R : Fin m → Form k), ∃ s : ArtinGalois.Pair.Dat k → (Fin m → ℝ), Measurable s ∧
      (IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)) ∧ ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s y) = y) := by
    intro m R
    by_cases hR : IsUnramifiedConfiguration Sg R
    · obtain ⟨s, h1, h2, h3⟩ := hBor m (configurationStabiliser R) (configurationDatum Sg R) (continuous_configurationDatum Sg R) (fib_iff hF R hR)
      exact ⟨s, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hR⟩
  choose s0 hs0 hsA using hsx
  let s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ := fun {m} R => s0 m R
  have hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R) := fun R => hs0 _ R
  have hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y :=
    fun R hR => (hsA _ R hR).2
  have hAm : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)) :=
    fun R hR => (hsA _ R hR).1
  have hcov : ∀ᵐ x ∂ν, ∃ (m : ℕ) (π : Fin m → Form k) (t : Fin m → ℝ), ∑ a, (π a).out.1.n = r ∧ IsUnramifiedConfiguration Sg π ∧
      x = configurationDatum Sg π t := hae.mono fun x ⟨S, hS⟩ => hCov hTN hT hNP hFO k Sg r S x hS
  have hae2 : ∀ᵐ x ∂ν, (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, x v 0 = (r : ℂ) :=
    hcov.mono fun x ⟨m, π, t, hr', _, hx⟩ => x_facts π t hr' x hx
  have hm_lt : ∀ {m : ℕ} (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → m < r + 1 := fun {m} π h => by
    have : m ≤ ∑ a, (π a).out.1.n := by
      calc m = ∑ _a : Fin m, 1 := by simp
        _ ≤ ∑ a, (π a).out.1.n := Finset.sum_le_sum fun a _ => (π a).out.1.pos
    omega
  let bd : CfK k r → ArtinGalois.Pair.Dat k → ℝ := fun c x => ((c.1.val.factorial : ℝ))⁻¹ *
    (if IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1) then ((ConfigurationStabiliserFinset c.2.1).card : ℝ) else 0)
  have hlift : ∀ c : CfK k r, ∀ᵐ x ∂ν, ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x =
      ((bd c x : ℝ) : ℂ) := fun c => by
    filter_upwards [hae2] with x hx
    rw [lift_one (s := s) hF hsec c.2.1 x hx.1 (fun v hv => by rw [c.2.2]; exact hx.2 v hv)]
    simp only [bd]
    split_ifs <;> push_cast <;> rfl
  have hpt : ∀ᵐ x ∂ν, HasSum (fun c : CfK k r => bd c x) 1 := by
    filter_upwards [hcov] with x ⟨m₀, π₀, t₀, hr₀, hπ₀, hx⟩
    have h := pt_sum (s := s) (hm_lt π₀ hr₀) hr₀ hF hsec hπ₀ t₀ x hx
    have hx' := x_facts π₀ t₀ hr₀ x hx
    have heq : (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x) =
        fun c => ((bd c x : ℝ) : ℂ) := by
      funext c
      rw [lift_one (s := s) hF hsec c.2.1 x hx'.1 (fun v hv => by rw [c.2.2]; exact hx'.2 v hv)]
      simp only [bd]
      split_ifs <;> push_cast <;> rfl
    rw [heq, ← Complex.ofReal_one] at h
    exact Complex.hasSum_ofReal.1 h
  refine ⟨sliceSpectralMeasure Sg ν s hs d hd hd1, fun m π hπ F hFm hFb => ident1 (s := s) hF hs hsec hAm d hd hd1 r hae2 π hπ F hFm hFb,
    ?_, ?_⟩
  · have hterm : ∀ c : CfK k r, ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, d (configurationDatum Sg c.2.1 t) ∂(Lν Sg ν s c.2.1) =
        ∫ x, ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x * d x ∂ν := by
      intro c
      have h1 := ident1 (s := s) hF hs hsec hAm d hd hd1 r hae2 c.2.1 c.2.2 (fun _ => (1 : ℂ)) measurable_const
        ⟨1, fun _ => by simp⟩
      simp only [one_mul] at h1
      rw [← h1, ← integral_const_mul]
      congr 1; funext x; ring
    show HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, d (configurationDatum Sg c.2.1 t) ∂(Lν Sg ν s c.2.1)) _
    simp only [hterm]
    refine hasSum_integral_of_dominated_convergence bd (fun c => ?_) (fun c => ?_) ?_ ?_ ?_
    · have hm : Measurable fun x => (((bd c x : ℝ) : ℂ)) * d x := by
        refine (Complex.measurable_ofReal.comp (measurable_const.mul ?_)).mul hd
        exact Measurable.ite (ind_meas hAm c.2.1) measurable_const measurable_const
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hlift c] with x hx
      rw [hx]
    · filter_upwards [hlift c] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ bd c x := by
        simp only [bd]; split_ifs <;> positivity
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (hd1 x)
    · filter_upwards [hpt] with x hx
      exact hx.summable
    · exact (integrable_const (1 : ℝ)).congr (hpt.mono fun x hx => hx.tsum_eq.symm)
    · filter_upwards [hcov] with x ⟨m₀, π₀, t₀, hr₀, hπ₀, hx⟩
      have h := (pt_sum (s := s) (hm_lt π₀ hr₀) hr₀ hF hsec hπ₀ t₀ x hx).mul_right (d x)
      rw [one_mul] at h
      exact h
  · show ∑' c : CfK k r, Lν Sg ν s c.2.1 Set.univ ≤ _
    simp only [Lν_univ (s := s) hs hAm ν]
    have hgm : ∀ c : CfK k r, AEMeasurable (fun x => if IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1) then
        ((ConfigurationStabiliserFinset c.2.1).card : ENNReal) else 0) ν := fun c =>
      (Measurable.ite (ind_meas hAm c.2.1) measurable_const measurable_const).aemeasurable
    rw [← lintegral_tsum hgm]
    calc ∫⁻ x, ∑' c : CfK k r, (if IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1) then ((ConfigurationStabiliserFinset c.2.1).card : ENNReal)
          else 0) ∂ν ≤ ∫⁻ _, (r.factorial : ENNReal) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hcov] with x ⟨m₀, π₀, t₀, hr₀, hπ₀, hx⟩
          rw [pt_mass (hm_lt π₀ hr₀) hr₀ hF hπ₀ t₀ x hx]
          have := hm_lt π₀ hr₀
          exact_mod_cast Nat.factorial_le (by omega)
      _ = _ := lintegral_const _
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
