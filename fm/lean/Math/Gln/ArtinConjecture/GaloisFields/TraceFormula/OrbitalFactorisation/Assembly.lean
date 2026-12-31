import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.InfiniteProductIntegral
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.PureData
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.OrbL ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L9
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mon_meas (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) : Measurable (mon T Tw n gc i μ) := by
  unfold mon mono Finsupp.prod
  exact Finset.measurable_prod _ fun p _ => (ArtinGaloisProofs.A6Poly.meas_x (W0 T Tw n gc) i p).pow_const _

theorem prod_eq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (hmono : ∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) (hcof : ∀ᶠ v in cofinite, f v = 1)
    (hS1 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f v y = 1) (hP : IsUniformPureDatum T Tw n gc g i f Φf Φs Φi) :
    ∏ᶠ v, LocalWhittakerValue₂ g n Φs Φi v = ∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK := by
  obtain ⟨Ω, mΩ, ν, p, hν, hp, hmap, hW⟩ := pure_data T Tw n gc g i f Φf Φs Φi hP hS1
  have hW1 : ∀ v, f v = 1 → LocalWhittakerValue₂ g n Φs Φi v = 1 := fun v hv => by
    rw [hW v, hv]; exact int_one _ (hν v)
  have hfin : {v | ¬ f v = 1}.Finite := Filter.eventually_cofinite.mp hcof
  set T0 := hfin.toFinset with hT0
  have hsub : Function.mulSupport (LocalWhittakerValue₂ g n Φs Φi) ⊆ T0 := fun v hv => by
    rw [hT0, Set.Finite.coe_toFinset]; intro h; exact hv (hW1 v h)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := isProbabilityMeasure_localMeasure T Tw n gc
  have hFx : ∀ x, mon T Tw n gc i μ x = ∏ v ∈ T0, f v (x v) := fun x => by
    rw [mon, ← hmono x]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [hT0, Set.Finite.coe_toFinset]; intro h; exact hv (congrFun h (x v))
  have := @int_prod_fin (places k).V (fun v => grp n ((places k).split v)) _ (W0 T Tw n gc).hμ hprob Ω mΩ ν hν p hp
    hmap T0 f (mon T Tw n gc i μ) (mon_meas T Tw n gc i μ) hFx (fun _ => 1)
  rw [TowerWithFamilies.μK]
  exact (Finset.prod_congr rfl fun v _ => hW v).trans this.symm

theorem asm3 : J3 := by
  intro hF hC hU hConv k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hκ⟩ := hF hC hU hConv k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hTw S i μ hSW hμ => ?_⟩
  obtain ⟨hSup, x, hx⟩ := hSW
  obtain ⟨K0, hK⟩ := hκ κ hκ' Tw hTw S x hSup hx
  have key : ∀ μ', IsSupportedOffS T Tw n gc μ' → g.H _ 0 (S.Φ i μ') ab 1 =
      K0 * ∫ y, mon T Tw n gc i μ' y ∂(W0 T Tw n gc).μK := by
    intro μ' hμ'
    obtain ⟨D, hD⟩ := hx.2.2.2.2.2.2 i μ' hμ'
    rw [hK i μ' D hμ' hD]
    obtain ⟨f, hmono, hoff, hP, -⟩ := hD
    have hS1 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f v y = 1 := fun v hv y => by
      rw [hoff v fun p hp hpv => hμ' p hp (hpv ▸ hv)]; rfl
    have hcof : ∀ᶠ v in cofinite, f v = 1 := by
      refine Filter.eventually_cofinite.mpr ((μ'.support.image pl).finite_toSet.subset fun v hv => ?_)
      by_contra hc
      apply hv
      refine hoff v fun p hp hpv => hc ?_
      rw [Finset.coe_image]; exact ⟨p, hp, hpv⟩
    rw [prod_eq T Tw n gc g i μ' f (S.Φf i μ') D.Φs D.Φi hmono hcof hS1 hP]
  have h0 : (1 : ℂ) = K0 * ∫ y, mon T Tw n gc i 0 y ∂(W0 T Tw n gc).μK :=
    (S.norm i).symm.trans (key 0 fun p hp => by simp at hp)
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := isProbabilityMeasure_localMeasure T Tw n gc
  have hm0 : ∫ y, mon T Tw n gc i 0 y ∂(W0 T Tw n gc).μK = 1 := by
    simp only [mon, mono]
    exact int_one _ (by rw [TowerWithFamilies.μK]; infer_instance)
  rw [hm0, mul_one] at h0
  rw [key μ hμ, ← h0, one_mul]
end ArtinGaloisProofs.LocalOrbitalIntegrals
