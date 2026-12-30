import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.JointCalculusKey
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.AssemblyKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def SpectralSupportRegion (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Set (Dat k) :=
  {x | (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
    (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m}

theorem q_pos (v : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem regular_of_mem_spectralSupportRegion (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (hx : x ∈ SpectralSupportRegion Sg r) : IsPowerSumDatumOff Sg r x := by
  refine ⟨hx.1, fun v hv => ?_⟩
  obtain ⟨t, ht, hs⟩ := hx.2 v hv
  refine ⟨t, fun i h0 => ?_, hs⟩
  have h1 := (ht i).1
  rw [h0, norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos (q_pos v) _))

theorem measurableSet_spectralSupportRegion (Sg : Finset (RamanujanSelberg.Pl k)) : MeasurableSet (SpectralSupportRegion Sg r) := by
  haveI : Countable (RamanujanSelberg.Pl k) := countable_pl' k
  have hE : ∀ v : RamanujanSelberg.Pl k, MeasurableSet {y : ℕ → ℂ | ∃ t : Fin r → ℂ,
      (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, y m = ∑ i, t i ^ m} := by
    intro v
    set K : Set (Fin r → ℂ) := Set.univ.pi fun _ => {z : ℂ | RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}
    have hK : IsCompact K := isCompact_univ_pi fun _ =>
      (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.2 hz.2)
    have hc : Continuous fun t : Fin r → ℂ => fun m : ℕ => ∑ i, t i ^ m :=
      continuous_pi fun m => continuous_finsetSum _ fun i _ => (continuous_apply i).pow m
    have hI : IsCompact ((fun t : Fin r → ℂ => fun m : ℕ => ∑ i, t i ^ m) '' K) := hK.image hc
    convert hI.isClosed.measurableSet using 1
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, K, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨t, ht, hs⟩; exact ⟨t, ht, funext fun m => (hs m).symm⟩
    · rintro ⟨t, ht, hs⟩; exact ⟨t, ht, fun m => (congrFun hs m).symm⟩
  have h1 : MeasurableSet {x : Dat k | ∀ v ∈ Sg, x v = 0} := by
    have : {x : Dat k | ∀ v ∈ Sg, x v = 0} = ⋂ v ∈ Sg, (fun x : Dat k => x v) ⁻¹' {0} := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun v _ => (measurable_pi_apply v) (measurableSet_singleton 0)
  have h2 : MeasurableSet {x : Dat k | ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
      (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m} := by
    have : {x : Dat k | ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
        (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m} =
        ⋂ v : RamanujanSelberg.Pl k, {x : Dat k | v ∉ Sg → ∃ t : Fin r → ℂ,
          (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m} := by
      ext x; simp
    rw [this]
    refine MeasurableSet.iInter fun v => ?_
    by_cases hv : v ∈ Sg
    · simp [hv]
    · simp only [hv, not_false_eq_true, true_implies]
      have hm : Measurable fun x : Dat k => x v := measurable_pi_apply v
      exact hm (hE v)
  exact h1.inter h2

theorem phi_kill [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (hC : IsCalc Z Sg Φ Rop)
    (hS2 : ∀ v, Z.L2 Sg v → ∃ ν d, Z.IsMixedSpectralMeasure Sg v v ν d) :
    ∀ f ∈ SphericalClosedSpan Z Sg, Φ ((SpectralSupportRegion Sg r)ᶜ.indicator (1 : Dat k → ℂ)) f = 0 := by
  set c : Dat k → ℂ := (SpectralSupportRegion Sg r)ᶜ.indicator 1 with hcdef
  have hc : IsBoundedMeasurable₃ c := ⟨measurable_const.indicator (measurableSet_spectralSupportRegion Sg).compl, 1, fun x => by
    by_cases h : x ∈ (SpectralSupportRegion Sg r)ᶜ <;> simp [hcdef, h]⟩
  have hcs : star c = c := by
    funext x; by_cases h : x ∈ (SpectralSupportRegion Sg r)ᶜ <;> simp [hcdef, h]
  have hcc : c * c = c := by
    funext x; by_cases h : x ∈ (SpectralSupportRegion Sg r)ᶜ <;> simp [hcdef, h]
  have hgen : ∀ (v : RamanujanSelberg.G k r → ℂ) (hv : Z.L2 Sg v), Φ c (hv.2.2.2.toLp v) = 0 := by
    intro v hv
    obtain ⟨ν, d, hsp⟩ := hS2 v hv
    have h0 : ∫ x, c x * d x ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hsp.2.2.2.1] with x hx
      have : x ∉ (SpectralSupportRegion Sg r)ᶜ := fun h => h hx
      simp [hcdef, this]
    have e := hC.2.2.2.2 v v ν d c hv hv hsp hc
    rw [h0] at e
    have : inner ℂ (Φ c (hv.2.2.2.toLp v)) (Φ c (hv.2.2.2.toLp v)) = 0 := by
      have h1 := phi_adj hC hc (hv.2.2.2.toLp v) (Φ c (hv.2.2.2.toLp v))
      rw [hcs] at h1
      rw [h1, ← ContinuousLinearMap.mul_apply, ← hC.1 c c hc hc, hcc, ← e]
    exact inner_self_eq_zero.1 this
  intro f hf
  have hle : SphericalClosedSpan Z Sg ≤ LinearMap.ker (Φ c : FundamentalDomainL2 Z →ₗ[ℂ] FundamentalDomainL2 Z) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Φ c).isClosed_ker
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hgen v hv
  have := hle hf
  rwa [LinearMap.mem_ker] at this

end ArtinGaloisProofs.SpectralDisintegrationKey
