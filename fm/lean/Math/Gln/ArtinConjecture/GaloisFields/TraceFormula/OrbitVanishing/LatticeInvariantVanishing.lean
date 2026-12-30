import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbitVanishing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

def sl (H : Subgroup G) (A : Set G) (g : G) : Set H := {h | (h : G) * g ∈ A}

theorem sl_meas (H : Subgroup G) {A : Set G} (hA : MeasurableSet A) (g : G) : MeasurableSet (sl H A g) :=
  hA.preimage ((continuous_subtype_val.mul continuous_const).measurable)

theorem null_slice (H : Subgroup G) (μ : Measure G) (ν : Measure H) [SFinite ν] (β : G → ℝ) (hβc : Continuous β)
    (hnn : ∀ g, 0 ≤ β g)
    (hβ : ∀ f : G → ENNReal, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, f (h * g) ∂ν ∂μ)
    {A : Set G} (hA : μ A = 0) : ∀ᵐ g ∂μ, β g ≠ 0 → ν (sl H A g) = 0 := by
  set A' := toMeasurable μ A
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable μ A
  have hA'0 : μ A' = 0 := by rw [measure_toMeasurable]; exact hA
  have e1 : ∀ g, ∫⁻ h : H, A'.indicator 1 ((h : G) * g) ∂ν = ν (sl H A' g) := by
    intro g
    rw [← lintegral_indicator_one (sl_meas H hA'm g)]
    rfl
  have hm : Measurable fun g : G => ENNReal.ofReal (β g) * ∫⁻ h : H, A'.indicator 1 ((h : G) * g) ∂ν := by
    refine (ENNReal.measurable_ofReal.comp hβc.measurable).mul ?_
    have hc : Continuous fun p : G × H => (p.2 : G) * p.1 :=
      (continuous_subtype_val.comp continuous_snd).mul continuous_fst
    exact ((measurable_one.indicator hA'm).comp hc.measurable).lintegral_prod_right'
  have h0 := hβ (A'.indicator 1) (measurable_one.indicator hA'm)
  rw [lintegral_indicator_one hA'm, hA'0, eq_comm, lintegral_eq_zero_iff hm] at h0
  filter_upwards [h0] with g hg hb
  have hpos : ENNReal.ofReal (β g) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact lt_of_le_of_ne (hnn g) (Ne.symm hb)
  have := hg
  simp only [Pi.zero_apply, e1, mul_eq_zero, hpos, false_or] at this
  exact measure_mono_null (fun h hh => subset_toMeasurable μ A hh) this

theorem countSub (H : Subgroup G) (Γ : Subgroup G) [Countable Γ] : Countable (Γ.subgroupOf H) :=
  Function.Injective.countable (f := fun x : Γ.subgroupOf H => (⟨x.1.1, x.2⟩ : Γ)) fun x y h => by
    have : x.1.1 = y.1.1 := congrArg (fun z : Γ => (z : G)) h
    exact Subtype.ext (Subtype.ext this)

theorem fd_int_zero (H : Subgroup G) (ν : Measure H) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (Γ : Subgroup G) [Countable Γ] (ξ : H → ℂ) (hξm : ∀ a b, ξ (a * b) = ξ a * ξ b)
    (hξΓ : ∀ γ : Γ.subgroupOf H, ξ γ = 1) (h₀ : H) (hh₀ : ξ h₀ ≠ 1) {S : Set H} (hSm : MeasurableSet S)
    (hS : IsFundamentalDomain (Γ.subgroupOf H) S ν) : ∫ h in S, ξ h ∂ν = 0 := by
  have := countSub H Γ
  set S' : Set H := (fun h => h * h₀) ⁻¹' S
  have hS'm : MeasurableSet S' := hSm.preimage (measurable_mul_const h₀)
  have hS' : IsFundamentalDomain (Γ.subgroupOf H) S' ν :=
    hS.preimage_of_equiv (measurePreserving_mul_right ν h₀).quasiMeasurePreserving (e := id)
      Function.bijective_id (fun γ x => by simp [Subgroup.smul_def, mul_assoc])
  have eq1 : ∫ h in S', ξ h ∂ν = ∫ h in S, ξ h ∂ν :=
    hS'.setIntegral_eq hS (fun γ x => by rw [Subgroup.smul_def, smul_eq_mul, hξm, hξΓ, one_mul])
  have eq2 : ∫ h in S, ξ h ∂ν = ξ h₀ * ∫ h in S', ξ h ∂ν := by
    rw [← integral_indicator hSm, ← integral_indicator hS'm, ← integral_mul_right_eq_self _ h₀,
      ← integral_const_mul]
    congr 1; funext h
    by_cases hh : h * h₀ ∈ S
    · have hh' : h ∈ S' := hh
      rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh', hξm, mul_comm]
    · have hh' : h ∉ S' := hh
      rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh', mul_zero]
  rw [eq1] at eq2
  have : (1 - ξ h₀) * ∫ h in S, ξ h ∂ν = 0 := by rw [sub_mul, one_mul, ← eq2, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hh₀
  · exact h

theorem fd_hull (μ : Measure G) (Γ : Subgroup G) [Countable Γ] [SMulInvariantMeasure Γ G μ] {E : Set G}
    (hE : IsFundamentalDomain Γ E μ) : IsFundamentalDomain Γ (toMeasurable μ E) μ := by
  have hEt : toMeasurable μ E =ᵐ[μ] E := hE.nullMeasurableSet.toMeasurable_ae_eq
  refine IsFundamentalDomain.mk'' (measurableSet_toMeasurable μ E).nullMeasurableSet ?_ ?_ ?_
  · filter_upwards [hE.ae_covers] with x ⟨γ, hγ⟩ using ⟨γ, subset_toMeasurable μ E hγ⟩
  · intro γ hγ
    have h1 : γ • toMeasurable μ E =ᵐ[μ] γ • E := by
      have := (measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.preimage_ae_eq hEt
      simpa [Set.preimage_smul_inv] using this
    have h0 : AEDisjoint μ (γ • E) E := by
      have := hE.aedisjoint hγ
      simpa [Function.onFun] using this
    exact h0.congr h1 hEt
  · intro γ; exact (measurePreserving_smul γ μ).quasiMeasurePreserving

theorem good_slice (H : Subgroup G) (μ : Measure G) (ν : Measure H) [SFinite ν] (β : G → ℝ) (hβc : Continuous β)
    (hnn : ∀ g, 0 ≤ β g)
    (hβ : ∀ f : G → ENNReal, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, f (h * g) ∂ν ∂μ)
    (Γ : Subgroup G) [Countable Γ] (hΓ : Γ ≤ H) {t : Set G} (ht : MeasurableSet t)
    (hE : IsFundamentalDomain Γ t μ) : ∀ᵐ g ∂μ, β g ≠ 0 → IsFundamentalDomain (Γ.subgroupOf H) (sl H t g) ν := by
  have := countSub H Γ
  let ι : Γ.subgroupOf H → Γ := fun x => ⟨x.1.1, x.2⟩
  have hι : Function.Injective ι := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : Γ => (z : G)) h))
  have hC : μ {x | ¬ ∃ γ : Γ, γ • x ∈ t} = 0 := ae_iff.1 hE.ae_covers
  have h1 := null_slice H μ ν β hβc hnn hβ hC
  have h2 : ∀ᵐ g ∂μ, ∀ p : Γ.subgroupOf H × Γ.subgroupOf H, p.1 ≠ p.2 → β g ≠ 0 →
      ν (sl H ((ι p.1 • t) ∩ (ι p.2 • t)) g) = 0 := by
    rw [ae_all_iff]; intro p
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun g h => absurd hp h
    · filter_upwards [null_slice H μ ν β hβc hnn hβ (hE.aedisjoint (fun h => hp (hι h)))] with g hg _ hb
      exact hg hb
  filter_upwards [h1, h2] with g hg1 hg2 hb
  refine ⟨(sl_meas H ht g).nullMeasurableSet, ?_, ?_⟩
  · rw [ae_iff]
    refine measure_mono_null ?_ (hg1 hb)
    intro h hh
    simp only [Set.mem_ofPred_eq, not_exists] at hh
    simp only [sl, Set.mem_ofPred_eq, not_exists]
    intro γ hγ
    refine hh ⟨⟨γ.1, hΓ γ.2⟩, γ.2⟩ ?_
    simpa [sl, Subgroup.smul_def, mul_assoc] using hγ
  · intro γ γ' hne
    show ν ((γ • sl H t g) ∩ (γ' • sl H t g)) = 0
    have key : (γ • sl H t g) ∩ (γ' • sl H t g) = sl H ((ι γ • t) ∩ (ι γ' • t)) g := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, sl, Set.mem_ofPred_eq,
        Subgroup.smul_def, smul_eq_mul, ι]
      simp [mul_assoc]
    rw [key]; exact hg2 (γ, γ') hne hb

theorem van_abs (hW : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) (H : Subgroup G) (hH : IsClosed (H : Set G)) (μ : Measure G)
    [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsInvInvariant] (Γ : Subgroup G) [Countable Γ]
    (hΓ : Γ ≤ H) {E : Set G} (hE : IsFundamentalDomain Γ E μ) (ξ : H → ℂ) (hξm : ∀ a b, ξ (a * b) = ξ a * ξ b)
    (hξΓ : ∀ γ : Γ.subgroupOf H, ξ γ = 1) (h₀ : H) (hh₀ : ξ h₀ ≠ 1) (f : G → ℂ)
    (hf : ∀ (h : H) (x : G), f (h * x) = ξ h * f x) (hi : IntegrableOn f E μ) : ∫ x in E, f x ∂μ = 0 := by
  obtain ⟨β, hc, hnn, -, -, hlin, hbo⟩ := hW G H μ ν hH inferInstance inferInstance inferInstance
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hR : ν.IsMulRightInvariant := by
    have h := (inferInstance : ν.inv.IsMulRightInvariant)
    rwa [Measure.inv_eq_self] at h
  set t := toMeasurable μ E
  have ht : MeasurableSet t := measurableSet_toMeasurable μ E
  have hEt : t =ᵐ[μ] E := hE.nullMeasurableSet.toMeasurable_ae_eq
  have hFt : IsFundamentalDomain Γ t μ := fd_hull μ Γ hE
  have hit : IntegrableOn f t μ := hi.congr_set_ae hEt
  rw [← setIntegral_congr_set hEt, ← integral_indicator ht]
  have hint : Integrable (t.indicator f) μ := (integrable_indicator_iff ht).2 hit
  rw [(hbo _ hint).2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [good_slice H μ ν β hc hnn hlin Γ hΓ ht hFt] with g hg
  show (β g : ℂ) * ∫ h : H, t.indicator f (h * g) ∂ν = 0
  by_cases hb : β g = 0
  · simp [hb]
  have e : (fun h : H => t.indicator f (h * g)) = fun h => (sl H t g).indicator ξ h * f g := by
    funext h
    by_cases hh : (h : G) * g ∈ t
    · have hh' : h ∈ sl H t g := hh
      rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh', hf]
    · have hh' : h ∉ sl H t g := hh
      rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh', zero_mul]
  rw [e, integral_mul_const, integral_indicator (sl_meas H ht g),
    fd_int_zero H ν Γ ξ hξm hξΓ h₀ hh₀ (sl_meas H ht g) (hg hb), zero_mul, mul_zero]

end ArtinGaloisProofs.NoncontributingOrbitVanishing
