import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.KernelEvaluationKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem fam_exists [IsTotallyComplex k] (hGE : GE1) (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)) (hev : IsEvaluationFamily Z Sg T ev) (ν : Measure (Dat k × ℂ)) [IsFiniteMeasure ν]
    (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) (hU : ∀ f, U f ∈ SphericalClosedSpan Z Sg) : ∃ E, IsFibreFamily₂ Z Sg ev ν U E := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  haveI := rationalPoints_countable (k := k) (r := r)
  set c : RamanujanSelberg.G k r → Lp ℂ 2 ν := fun g => (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm ((ev g).comp U) with hc
  have hcc : Continuous c :=
    (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm.continuous.comp (hev.1.clm_comp continuous_const)
  have hci : ∀ g φ, inner ℂ (c g) φ = ev g (U φ) := fun g φ => by
    rw [hc, InnerProductSpace.toDual_symm_apply]; rfl
  have cK : ∀ g, ∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, c (g * RamanujanSelberg.finitePlaceEmbedding v y) = c g := fun g v hv y hy =>
    ext_inner_right ℂ fun φ => by
      obtain ⟨hL, _⟩ := hev.2.2 _ (hU φ)
      rw [hci, hci]; exact hL.2.2.1 v hv y hy g
  have cA : ∀ (a : RationalGeneralLinear k r) g, c (a.1 * g) = c g := fun a g =>
    ext_inner_right ℂ fun φ => by
      obtain ⟨hL, _⟩ := hev.2.2 _ (hU φ)
      rw [hci, hci]; exact hL.2.1 a g
  set H : Subgroup (RamanujanSelberg.G k r) :=
    Subgroup.closure {h | ∃ v ∉ Sg, ∃ y ∈ RamanujanSelberg.KO v r, h = RamanujanSelberg.finitePlaceEmbedding v y} with hH
  have cH : ∀ h ∈ H, ∀ g, c (g * h) = c g := by
    intro h hh
    refine Subgroup.closure_induction (p := fun h _ => ∀ g, c (g * h) = c g) ?_ ?_ ?_ ?_ hh
    · rintro x ⟨v, hv, y, hy, rfl⟩ g; exact cK g v hv y hy
    · intro g; rw [mul_one]
    · intro x y _ _ hx hy g; rw [← mul_assoc, hy, hx]
    · intro x _ hx g; rw [← hx (g * x⁻¹), inv_mul_cancel_right]
  letI : MeasurableSpace (RamanujanSelberg.G k r ⧸ H) := borel _
  haveI : BorelSpace (RamanujanSelberg.G k r ⧸ H) := ⟨rfl⟩
  have hmk : Continuous (QuotientGroup.mk : RamanujanSelberg.G k r → RamanujanSelberg.G k r ⧸ H) := continuous_quot_mk
  set cq : RamanujanSelberg.G k r ⧸ H → Lp ℂ 2 ν := Quotient.lift c (fun a b hab => by
    have : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    rw [← cH _ this a, mul_inv_cancel_left]) with hcq
  have cqc : Continuous cq := continuous_quot_lift _ hcc
  set μQ : Measure (RamanujanSelberg.G k r ⧸ H) := Measure.map (QuotientGroup.mk : RamanujanSelberg.G k r → RamanujanSelberg.G k r ⧸ H) Z.μ.toFinite
  haveI : IsFiniteMeasure μQ := Measure.isFiniteMeasure_map _ _
  haveI : SigmaFinite μQ := inferInstance
  obtain ⟨E0, hE0m, hE0⟩ := hGE (Dat k × ℂ) (RamanujanSelberg.G k r ⧸ H) ν μQ cq cqc
  have hae : ∀ᵐ g ∂Z.μ, (fun p => E0 (p, (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H))) =ᵐ[ν] c g := by
    have h1 : ∀ᵐ g ∂Z.μ.toFinite, (fun p => E0 (p, (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H))) =ᵐ[ν] cq (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H) :=
      ae_of_ae_map hmk.measurable.aemeasurable hE0
    rw [ae_toFinite] at h1
    exact h1
  have hEm : Measurable fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => star (E0 (q.1, (q.2 : RamanujanSelberg.G k r ⧸ H))) :=
    continuous_star.measurable.comp (hE0m.comp (measurable_fst.prodMk (hmk.measurable.comp measurable_snd)))
  refine ⟨fun p (g : RamanujanSelberg.G k r) => star (E0 (p, (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H))), hEm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hae] with g hg
    exact (Lp.memLp (c g)).star.ae_eq (hg.mono fun p hp => by simp only [Pi.star_apply]; exact congrArg star hp.symm)
  · filter_upwards [hae] with g hg
    intro φ
    rw [← hci g φ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg] with p h1
    rw [← h1]; simp [mul_comm]
  · intro p g v hv y hy
    show star (E0 (p, ((g * RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) : RamanujanSelberg.G k r ⧸ H))) = star (E0 (p, (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H)))
    have : ((g * RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) : RamanujanSelberg.G k r ⧸ H) = (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H) := by
      rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]
      exact H.inv_mem (Subgroup.subset_closure ⟨v, hv, y, hy, rfl⟩)
    rw [this]
  · rw [ae_all_iff]
    intro a
    have h1 : ∀ᵐ g ∂Z.μ, (fun p => E0 (p, ((a.1 * g : RamanujanSelberg.G k r) : RamanujanSelberg.G k r ⧸ H))) =ᵐ[ν] c (a.1 * g) :=
      (measurePreserving_mul_left Z.μ a.1).quasiMeasurePreserving.ae hae
    have h2 : ∀ᵐ g ∂Z.μ, ∀ᵐ p ∂ν, star (E0 (p, ((a.1 * g : RamanujanSelberg.G k r) : RamanujanSelberg.G k r ⧸ H))) =
        star (E0 (p, (QuotientGroup.mk g : RamanujanSelberg.G k r ⧸ H))) := by
      filter_upwards [h1, hae] with g hg1 hg2
      filter_upwards [hg1, hg2] with p hp1 hp2
      rw [hp1, hp2, cA]
    refine (Measure.ae_ae_comm ?_).1 h2
    exact measurableSet_eq_fun
      (continuous_star.measurable.comp (hE0m.comp (measurable_snd.prodMk
        (hmk.measurable.comp ((measurable_const_mul a.1).comp measurable_fst)))))
      (continuous_star.measurable.comp (hE0m.comp (measurable_snd.prodMk (hmk.measurable.comp measurable_fst))))

theorem kfVer_of (hG : KfGr) (hQ : KfEq) : MeasurableFibreFamilyExists := by
  unfold MeasurableFibreFamilyExists
  intro hGE hSp2 hKer hAp hUn hVol k _ _ _ r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hR
  haveI : IsFiniteMeasure ν := hR.1
  obtain ⟨E, hF⟩ := fam_exists hGE Z Sg _ ev hev ν U hR.2.2.1
  refine ⟨E, hF.1, ?_, hF.2.1, fun φ hφ => ?_⟩
  swap
  · have hφm : MemLp φ 2 ν :=
      MemLp.of_bound hφ.1.aestronglyMeasurable hφ.2.choose (Filter.Eventually.of_forall hφ.2.choose_spec)
    filter_upwards [hF.2.2.1] with g hg
    rw [← hg (SquareIntegrableClass ν φ), SquareIntegrableClass, dif_pos hφm]
    refine integral_congr_ae ?_
    filter_upwards [hφm.coeFn_toLp] with p h1
    rw [h1]
  filter_upwards [hR.2.2.2.1, hG hKer hAp hUn hVol k r Z hr Sg _ ev hev ν U hR.1 E hF,
    hQ hSp2 hKer hAp hUn k r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hR E hF, hF.2.2.2.2] with p h1 h2 h3 h4
  exact ⟨h1.1.1, h1.1.2, (hF.1.comp measurable_prodMk_left).aestronglyMeasurable, h2, h4,
    fun v hv y hy => Filter.Eventually.of_forall fun g => hF.2.2.2.1 p g v hv y hy, h3⟩

end ArtinGaloisProofs.SmoothingAdjointKey
