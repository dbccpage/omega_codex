import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralFunctional
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralInvariance
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralCocycle
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGalois.ConeIntegralRelativeDegree

def CompDet : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ)
  (k : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℤ), X.Std → 0 < c → c < 1 / (2 * N) → (∀ (g : GL (Fin N) K) b, k (iK K N g • b) = k b) →
  (∀ (D₀ : Set X.Z), X.IsStrictFundamentalDomain D₀ → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
      (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, X.Short c z → f z = 0) →
      ∫ z in X.slab D₀, (k z.2 : ℂ) * f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ = 0) →
  ∀ b, k b = 0

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem isFund_mono (o : Fin (Fintype.card X.ι) ≃ X.ι) {c c' : ℝ} (hcc : c' ≤ c)
    {F : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hF : X.IsFund o c' F) : X.IsFund o c F := by
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨h1, fun e f hfi hfb => h2 e f hfi fun t ht => hfb t ?_, fun D hD f hfc hfi hfs =>
    h3 D hD f hfc hfi fun z hz => hfs z ?_⟩
  · obtain ⟨a, ha, v, hv, hl, hh⟩ := ht
    exact ⟨a, ha, v, hv, hl, fun y hy => lt_of_lt_of_le (hh y hy) hcc⟩
  · obtain ⟨v, hv, hl, hh⟩ := hz
    exact ⟨v, hv, hl, lt_of_lt_of_le hh hcc⟩

theorem fundAll_of (h : ArtinGalois.FundamentalChainRealization.SmallFund) : FundAll := by
  intro K _ _ N X o c hS hc hc'
  obtain ⟨c₀, hc₀, hF⟩ := h K N X o hS
  obtain ⟨F, hF1, hF2⟩ := hF (min c (c₀ / 2)) (lt_min hc (by linarith)) (lt_of_le_of_lt (min_le_right _ _)
    (by linarith))
  exact ⟨F, isFund_mono X o (min_le_left _ _) hF1, hF2⟩

set_option maxHeartbeats 800000 in
theorem intDet_of (h : CompDet) : IntDet := by
  intro K _ _ N X o c F k hS hc hc' hF hk hsum σ _
  refine h K N X c k hS hc hc' hk (fun D₀ hD₀ f hfc hfi hfs => ?_) _
  have hfc' : ∀ a, ContinuousOn (fun y => (k (y, a).2 : ℂ) * f (y, a)) X.cone :=
    fun a => show ContinuousOn (fun y => (k a : ℂ) * f (y, a)) X.cone from
      (continuousOn_const (c := ((k a : ℤ) : ℂ))).mul (hfc a)
  have hfi' : ∀ g z, (k (X.vertexAction₂ g z).2 : ℂ) * f (X.vertexAction₂ g z) = (k z.2 : ℂ) * f z :=
    fun g z => by rw [hfi g z]; exact congrArg (fun n : ℤ => (n : ℂ) * f z) (hk g z.2)
  have hfs' : ∀ z, X.Short c z → (k z.2 : ℂ) * f z = 0 := fun z hz => by rw [hfs z hz, mul_zero]
  have e := hF.2.2 D₀ hD₀ (fun z => (k z.2 : ℂ) * f z) hfc' hfi' hfs'
  refine e.symm.trans (Eq.trans ?_ (hsum D₀ hD₀ f hfc hfi hfs))
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hi : ∫ y in X.openSimplexCone τ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag τ).out ∧ X.detProduct₂ y * Setup.adet (X.tag τ).out ≤ Real.exp 1},
      (k (y, X.tag τ).2 : ℂ) * f (y, X.tag τ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
      (k (X.tag τ) : ℂ) * ∫ y in X.openSimplexCone τ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag τ).out ∧
        X.detProduct₂ y * Setup.adet (X.tag τ).out ≤ Real.exp 1}, f (y, X.tag τ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [mul_assoc]
  rw [hi]
  push_cast
  ring


set_option maxHeartbeats 800000 in
theorem compDet_of (hB : BumpEx) : CompDet := by
  intro K _ _ N X c k hS hc hc' hk hint b
  obtain ⟨D₀, hD₀, hb⟩ := hB K N X c hS hc hc'
  obtain ⟨f, hfc, hfi, hfs, hne⟩ := hb b
  set O : Set X.Z := {z | ∃ g : GL (Fin N) K, z.2 = iK K N g • b} with hO
  have hOm : MeasurableSet O :=
    measurable_snd (t := {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U | ∃ g : GL (Fin N) K, a = iK K N g • b}) MeasurableSpace.measurableSet_top
  have hOinv : ∀ (g : GL (Fin N) K) (z : X.Z), X.vertexAction₂ g z ∈ O ↔ z ∈ O := by
    intro g z
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨g⁻¹ * h, ?_⟩
      have e : z.2 = iK K N g⁻¹ • (X.vertexAction₂ g z).2 := by
        show z.2 = iK K N g⁻¹ • iK K N g • z.2
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      rw [e, hh, smul_smul, ← map_mul]
    · rintro ⟨h, hh⟩
      refine ⟨g * h, ?_⟩
      show iK K N g • z.2 = _
      rw [hh, smul_smul, ← map_mul]
  let f' : X.Z → ℂ := O.indicator f
  have hfc' : ∀ a, ContinuousOn (fun y => f' (y, a)) X.cone := by
    intro a
    by_cases ha : ∃ g : GL (Fin N) K, a = iK K N g • b
    · have : (fun y => f' (y, a)) = fun y => f (y, a) := funext fun y => Set.indicator_of_mem (show (y, a) ∈ O from ha) _
      rw [this]
      exact hfc a
    · have : (fun y => f' (y, a)) = fun _ => 0 := funext fun y => Set.indicator_of_notMem (show (y, a) ∉ O from ha) _
      rw [this]
      exact continuousOn_const
  have hfi' : ∀ g z, f' (X.vertexAction₂ g z) = f' z := by
    intro g z
    by_cases hz : z ∈ O
    · simp only [f', Set.indicator_of_mem hz, Set.indicator_of_mem ((hOinv g z).2 hz), hfi]
    · simp only [f', Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (hOinv g z).1 hz)]
  have hfs' : ∀ z, X.Short c z → f' z = 0 := by
    intro z hz
    by_cases hzO : z ∈ O
    · simp only [f', Set.indicator_of_mem hzO, hfs z hz]
    · simp only [f', Set.indicator_of_notMem hzO]
  have h := hint D₀ hD₀ f' hfc' hfi' hfs'
  have e : ∫ z in X.slab D₀, (k z.2 : ℂ) * f' z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ =
      (k b : ℂ) * ∫ z in X.slab D₀ ∩ O, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ := by
    rw [← setIntegral_indicator hOm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ O
    · obtain ⟨g, hg⟩ := hz
      have hkz : k z.2 = k b := by rw [hg, hk g b]
      simp only [f', Set.indicator_of_mem (show z ∈ O from ⟨g, hg⟩), hkz]
      ring
    · simp only [f', Set.indicator_of_notMem hz, mul_zero, zero_mul]
  rw [e] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact_mod_cast h0
  · exact absurd h0 hne

theorem relativeBoundaryDecomposition_of (h1 : RelDeg) (h2 : ArtinGalois.FundamentalChainRealization.SmallFund) (h3 : BumpEx) : ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition :=
  relativeBoundaryDecomposition_of_integralFunctional intInv intCoc (fundAll_of h2) h1 (intDet_of (compDet_of h3))

end ArtinGaloisProofs.RelativeBoundarySplit
