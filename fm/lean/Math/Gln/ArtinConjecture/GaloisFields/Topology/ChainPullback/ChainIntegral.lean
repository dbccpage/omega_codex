import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.SlabPreimage
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem slab_subset_cone (Z : Setup K N) {D : Set Z.Z} (hD : Z.IsStrictFundamentalDomain D) : Z.slab D ⊆ z6quo.coneCylinder Z :=
  fun z hz => hD.2.1 z hz.1

theorem measurableSet_slab_of_fundamentalDomain (Z : Setup K N) {D : Set Z.Z} (hD : Z.IsStrictFundamentalDomain D) : MeasurableSet (Z.slab D) :=
  show MeasurableSet (D ∩ SlabIntegralUnfolding.unitToExpBand Z) from hD.1.inter (SlabIntegralUnfolding.measurableSet_band₂ Z)

theorem enorm_cc (g : GL (Fin N) K) (a : ℂ) : ‖(z6quo.cc g : ℂ) * a‖ₑ = ENNReal.ofReal (z6quo.cc g) * ‖a‖ₑ := by
  rw [enorm_mul, ← ofReal_norm_eq_enorm (z6quo.cc g : ℂ), Complex.norm_real, Real.norm_of_nonneg (z6quo.cc_pos g).le]

theorem T_mem_band_iff (Z : Setup K N) (g : GL (Fin N) K) (z : Z.Z) : z6quo.T Z g z ∈ SlabIntegralUnfolding.unitToExpBand Z ↔ z ∈ SlabIntegralUnfolding.unitToExpBand Z := by
  simp only [SlabIntegralUnfolding.unitToExpBand, Set.mem_setOf_eq, z6quo.m_T]

theorem lintegral_slab_eq_of_invariant (Z : Setup K N) {D D' : Set Z.Z} (hD : Z.IsStrictFundamentalDomain D) (hD' : Z.IsStrictFundamentalDomain D') {f : Z.Z → ℂ}
    (hinv : ∀ g z, f (Z.vertexAction₂ g z) = f z) :
    ∫⁻ z in Z.slab D, ‖SlabIntegralUnfolding.F Z f z‖ₑ ∂Z.μ = ∫⁻ z in Z.slab D', ‖SlabIntegralUnfolding.F Z f z‖ₑ ∂Z.μ := by
  have conv : ∀ E : Set Z.Z, ∫⁻ z in E, (SlabIntegralUnfolding.unitToExpBand Z).indicator (fun z => ‖SlabIntegralUnfolding.F Z f z‖ₑ) z ∂Z.μ =
      ∫⁻ z in E ∩ SlabIntegralUnfolding.unitToExpBand Z, ‖SlabIntegralUnfolding.F Z f z‖ₑ ∂Z.μ := fun E => by
    rw [lintegral_indicator (SlabIntegralUnfolding.measurableSet_band₂ Z), Measure.restrict_restrict (SlabIntegralUnfolding.measurableSet_band₂ Z), Set.inter_comm]
  have key := lint_indep Z hD' hD ((SlabIntegralUnfolding.unitToExpBand Z).indicator fun z => ‖SlabIntegralUnfolding.F Z f z‖ₑ) fun g z hz => by
    by_cases hb : z ∈ SlabIntegralUnfolding.unitToExpBand Z
    · rw [Set.indicator_of_mem ((T_mem_band_iff Z g z).2 hb), Set.indicator_of_mem hb, ← enorm_cc,
        SlabIntegralUnfolding.F_T Z hinv g hz]
    · rw [Set.indicator_of_notMem (fun h => hb ((T_mem_band_iff Z g z).1 h)), Set.indicator_of_notMem hb, mul_zero]
  rw [conv, conv] at key
  exact key

theorem integral_slab_eq_of_fundamentalDomain (Z : Setup K N) {D D' : Set Z.Z} (hD : Z.IsStrictFundamentalDomain D) (hD' : Z.IsStrictFundamentalDomain D') {f : Z.Z → ℂ}
    (hinv : ∀ g z, f (Z.vertexAction₂ g z) = f z) (h1 : IntegrableOn (SlabIntegralUnfolding.F Z f) (Z.slab D) Z.μ)
    (h2 : IntegrableOn (SlabIntegralUnfolding.F Z f) (Z.slab D') Z.μ) :
    ∫ z in Z.slab D, SlabIntegralUnfolding.F Z f z ∂Z.μ = ∫ z in Z.slab D', SlabIntegralUnfolding.F Z f z ∂Z.μ := by
  have hi : ∀ E : Set Z.Z, IntegrableOn (SlabIntegralUnfolding.F Z f) (E ∩ SlabIntegralUnfolding.unitToExpBand Z) Z.μ →
      IntegrableOn ((SlabIntegralUnfolding.unitToExpBand Z).indicator (SlabIntegralUnfolding.F Z f)) E Z.μ := fun E h => by
    refine (integrable_indicator_iff (SlabIntegralUnfolding.measurableSet_band₂ Z)).2 ?_
    rw [IntegrableOn, Measure.restrict_restrict (SlabIntegralUnfolding.measurableSet_band₂ Z), Set.inter_comm]
    exact h
  have key := z6quo.indep Z hD hD' (hi D h1) (hi D' h2) fun g z hz => by
    by_cases hb : z ∈ SlabIntegralUnfolding.unitToExpBand Z
    · rw [Set.indicator_of_mem ((T_mem_band_iff Z g z).2 hb), Set.indicator_of_mem hb, SlabIntegralUnfolding.F_T Z hinv g hz]
    · rw [Set.indicator_of_notMem (fun h => hb ((T_mem_band_iff Z g z).1 h)), Set.indicator_of_notMem hb, mul_zero]
  rw [setIntegral_indicator (SlabIntegralUnfolding.measurableSet_band₂ Z), setIntegral_indicator (SlabIntegralUnfolding.measurableSet_band₂ Z)] at key
  exact key.symm

variable {X Y : Setup K N} (hVU : Y.U ≤ X.U)
include hVU

theorem chain_eq {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ}
    (hF : X.IsFund o c ch) {f : (mix X Y).Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) (mix X Y).cone) :
    ∑ σ' ∈ (pb X Y ch).support, (((pb X Y ch) σ' * (mix X Y).orient o σ' : ℤ) : ℂ) *
      ∫ y in (mix X Y).openSimplexCone σ' ∩ {y | 1 ≤ (mix X Y).detProduct₂ y * Setup.adet ((mix X Y).tag σ').out ∧
        (mix X Y).detProduct₂ y * Setup.adet ((mix X Y).tag σ').out ≤ Real.exp 1},
        f (y, (mix X Y).tag σ') * ((mix X Y).detProduct₂ y : ℂ) ^ (-(N : ℂ)) = chX X o ch (fsum X Y f) := by
  have hc := SlabIntegralUnfolding.card_pos X
  refine (sum_pullback_eq_sum_fibre X Y ch (fun σ' n => ((n * (mix X Y).orient o σ' : ℤ) : ℂ) *
      ∫ y in (mix X Y).openSimplexCone σ' ∩ {y | 1 ≤ (mix X Y).detProduct₂ y * Setup.adet ((mix X Y).tag σ').out ∧
        (mix X Y).detProduct₂ y * Setup.adet ((mix X Y).tag σ').out ≤ Real.exp 1},
        f (y, (mix X Y).tag σ') * ((mix X Y).detProduct₂ y : ℂ) ^ (-(N : ℂ)))
      (fun _ => by simp) (fun _ _ _ => by push_cast; ring)).trans ?_
  unfold chX
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  simp only [fsum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun x _ => integrableOn_mul_detProduct_cpow X (hf x) hc σ (hF.1 σ hσ).1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ht : (mix X Y).tag (lift' X Y σ x) = x := by
    unfold Setup.tag
    split
    · rfl
    · exact absurd hc ‹_›
  rw [ht, adet_out_eq_of_mem_fibre hVU hx]
  rfl

end ArtinGaloisProofs.z4pull
