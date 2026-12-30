import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralHeckeAction.Commutation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Filter MeasurableSpace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem int_mul {ν : Measure (Dat k × ℂ)} [IsFiniteMeasure ν] {F φ : Dat k × ℂ → ℂ} (hF : MemLp F 2 ν)
    (hφ : IsBoundedMeasurable₃ φ) : Integrable (fun p => F p * φ p) ν := by
  obtain ⟨B, hB⟩ := hφ.2
  exact (hF.integrable one_le_two).mul_bdd hφ.1.aestronglyMeasurable (Eventually.of_forall hB)

theorem boundedMeasurable_indicator_one {u : Set (Dat k × ℂ)} (hu : MeasurableSet u) : IsBoundedMeasurable₃ (u.indicator (1 : Dat k × ℂ → ℂ)) :=
  ⟨measurable_const.indicator hu, 1, fun p => by unfold Set.indicator; split_ifs <;> simp⟩

theorem setInt_eq {ν : Measure (Dat k × ℂ)} {u : Set (Dat k × ℂ)} (hu : MeasurableSet u) (F : Dat k × ℂ → ℂ) :
    ∫ p in u, F p ∂ν = ∫ p, F p * u.indicator 1 p ∂ν := by
  rw [← integral_indicator hu]
  congr 1; funext p; unfold Set.indicator; split_ifs <;> simp

example : CountablyGenerated (Dat k × ℂ) := inferInstance

variable [IsCMField k]

theorem hecke_ae_eq_truncatedHeckeEigenvalue_mul (hSp2 : BilinearSpectralMeasure) (hU : Unimod) (Z : Fix k r) (hr : 0 < r) {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ}
    {m : Fin n → Dat k → ℂ} {β : Fin n → RamanujanSelberg.G k r → ℂ}
    {Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} {Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} (hC : IsCalc Z Sg Φ Rop)
    (hW : ∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) {ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)}
    (hev : IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev) {u : FundamentalDomainL2 Z} {ν : Measure (Dat k × ℂ)} {U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z}
    (hrep : IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U) {E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ}
    (hEm : Measurable (Function.uncurry E)) (hE2 : ∀ᵐ g ∂Z.μ, MemLp (fun p => E p g) 2 ν)
    (hE3 : ∀ φ, IsBoundedMeasurable₃ φ → ∀ᵐ g ∂Z.μ, ∫ p, E p g * φ p ∂ν = ev g (U (SquareIntegrableClass ν φ)))
    {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (y : GL (Fin r) (v.adicCompletion k)) {R : ℝ} (hR : RamanujanSelberg.q v ^ (r : ℝ) ≤ R) :
    ∀ᵐ p ∂ν, ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke v y (E p) g = TruncatedHeckeEigenvalue v y R p.1 * E p g := by
  haveI := (hU k r Z).1
  haveI := hrep.1
  haveI := Z.h
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have hR0 : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _) hR
  have hG := boundedMeasurable_truncatedHeckeEigenvalue v y hR0
  obtain ⟨S, -, hS⟩ := exists_finset_hecke_eq_sum (k := k) (r := r) v y
  set G := TruncatedHeckeEigenvalue v y R
  set A : Dat k × ℂ → RamanujanSelberg.G k r → ℂ := fun p g => ∑ c ∈ S, E p (g * RamanujanSelberg.finitePlaceEmbedding v c.out) - G p.1 * E p g with hAdef
  have hcnt := finiteInterSets_countable (countable_countableGeneratingSet (α := Dat k × ℂ))
  have h1 : ∀ᵐ g ∂Z.μ, (∀ c ∈ S, MemLp (fun p => E p (g * RamanujanSelberg.finitePlaceEmbedding v c.out)) 2 ν) ∧ MemLp (fun p => E p g) 2 ν ∧
      ∀ w ∈ FiniteInterSets (countableGeneratingSet (Dat k × ℂ)), ∫ p in w, A p g ∂ν = 0 := by
    have hL2 : ∀ᵐ g ∂Z.μ, ∀ c ∈ S, MemLp (fun p => E p (g * RamanujanSelberg.finitePlaceEmbedding v c.out)) 2 ν :=
      (eventually_all_finset S).2 fun c _ => ae_mul_right Z.μ hE2 _
    have hw : ∀ᵐ g ∂Z.μ, ∀ w ∈ FiniteInterSets (countableGeneratingSet (Dat k × ℂ)),
        (∀ c ∈ S, ∫ p, E p (g * RamanujanSelberg.finitePlaceEmbedding v c.out) * w.indicator 1 p ∂ν =
          ev (g * RamanujanSelberg.finitePlaceEmbedding v c.out) (U (SquareIntegrableClass ν (w.indicator 1)))) ∧
        ∫ p, E p g * (G p.1 * w.indicator 1 p) ∂ν = ev g (U (SquareIntegrableClass ν (fun p => G p.1 * w.indicator 1 p))) ∧
        RamanujanSelberg.hecke v y (fun g => ev g (U (SquareIntegrableClass ν (w.indicator 1)))) g = ev g (Φ G (U (SquareIntegrableClass ν (w.indicator 1)))) := by
      rw [ae_ball_iff hcnt]
      intro w hw'
      have hb := boundedMeasurable_indicator_one (measurableSet_of_mem_finiteInterSets hw')
      filter_upwards [(eventually_all_finset S).2 fun c _ => ae_mul_right Z.μ (hE3 _ hb) (RamanujanSelberg.finitePlaceEmbedding v c.out),
        hE3 _ (boundedMeasurable_mul₃ (boundedMeasurable_comp_fst hG) hb), hecke_ae_eq_truncatedHeckeEigenvalue_calculus hSp2 hU Z hr hC hW hev hrep hv y hR hb] with g h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hL2, hE2, hw] with g hL hL0 hw
    refine ⟨hL, hL0, fun w hw' => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hw w hw'
    have hm := measurableSet_of_mem_finiteInterSets hw'
    have hb := boundedMeasurable_indicator_one hm
    rw [setInt_eq hm]
    have e4 : ∀ p, A p g * w.indicator 1 p = ∑ c ∈ S, E p (g * RamanujanSelberg.finitePlaceEmbedding v c.out) * w.indicator 1 p -
        E p g * (G p.1 * w.indicator 1 p) := fun p => by simp only [hAdef]; rw [sub_mul, Finset.sum_mul]; ring
    simp_rw [e4]
    rw [integral_sub (integrable_finset_sum _ fun c hc => int_mul (hL c hc) hb)
      (int_mul hL0 (boundedMeasurable_mul₃ (boundedMeasurable_comp_fst hG) hb)), integral_finset_sum _ fun c hc => int_mul (hL c hc) hb, e2,
      Finset.sum_congr rfl e1, hrep.2.2.2.2.1 G _ hG hb, ← e3, hS]
    exact sub_self _
  have h2 : ∀ᵐ g ∂Z.μ, ∀ᵐ p ∂ν, A p g = 0 := by
    filter_upwards [h1] with g hg
    obtain ⟨hL, hL0, hw⟩ := hg
    have hint : Integrable (fun p => A p g) ν := by
      obtain ⟨B, hB⟩ := (boundedMeasurable_comp_fst hG).2
      refine (integrable_finset_sum _ fun c hc => (hL c hc).integrable one_le_two).sub ?_
      exact (hL0.integrable one_le_two).bdd_mul (boundedMeasurable_comp_fst hG).1.aestronglyMeasurable (Eventually.of_forall hB)
    filter_upwards [ae_zero_cg hint hw] with p hp
    exact hp
  have hA : Measurable (fun z : RamanujanSelberg.G k r × (Dat k × ℂ) => A z.2 z.1) := by
    simp only [hAdef]
    refine (Finset.measurable_sum _ fun c _ => ?_).sub ((hG.1.comp (measurable_fst.comp measurable_snd)).mul ?_)
    · exact hEm.comp (measurable_snd.prodMk ((measurable_mul_const _).comp measurable_fst))
    · exact hEm.comp (measurable_snd.prodMk measurable_fst)
  have hmeas : MeasurableSet {z : RamanujanSelberg.G k r × (Dat k × ℂ) | A z.2 z.1 = 0} :=
    measurableSet_eq_fun hA measurable_const
  haveI : SigmaCompactSpace (RamanujanSelberg.G k r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite Z.μ := by
    first
      | exact Measure.IsHaarMeasure.sigmaFinite Z.μ
      | set_option synthInstance.maxHeartbeats 400000 in infer_instance
  haveI : SFinite Z.μ := instSFiniteOfSigmaFinite
  haveI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  haveI : SFinite ν := instSFiniteOfSigmaFinite
  have h3 := (Measure.ae_ae_comm (μ := Z.μ) (ν := ν) (p := fun g p => A p g = 0) hmeas).1 h2
  filter_upwards [h3] with p hp
  filter_upwards [hp] with g hg
  rw [hS]
  exact sub_eq_zero.1 hg

end ArtinGaloisProofs.FamilyHeckeAction
