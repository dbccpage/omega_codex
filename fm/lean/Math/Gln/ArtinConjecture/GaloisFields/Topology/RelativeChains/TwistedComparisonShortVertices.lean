import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.SmallCovering
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_cov
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble ArtinGaloisProofs.TwistedSlabComparison

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem short_below (X : Setup K N) {B : ℝ} {z : X.Z} (h : X.Short B z) : ∃ c₁, c₁ < B ∧ X.Short c₁ z := by
  obtain ⟨v, hv0, hlat, hl⟩ := h
  exact ⟨(X.scaleFreeLength z v + B) / 2, by linarith, v, hv0, hlat, by linarith⟩

theorem short_gap (X : Setup K N) {B : ℝ} (s : Finset X.Z) (h : ∀ z ∈ s, X.Short B z) :
    ∃ c₁, c₁ < B ∧ ∀ z ∈ s, X.Short c₁ z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨B - 1, by linarith, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a s ha ih =>
    obtain ⟨c₁, h1, h1'⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    obtain ⟨c₂, h2, h2'⟩ := short_below X (h a (Finset.mem_insert_self a s))
    refine ⟨max c₁ c₂, max_lt h1 h2, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · obtain ⟨v, hv0, hlat, hl⟩ := h2'
      exact ⟨v, hv0, hlat, lt_of_lt_of_le hl (le_max_right _ _)⟩
    · obtain ⟨v, hv0, hlat, hl⟩ := h1' z hz
      exact ⟨v, hv0, hlat, lt_of_lt_of_le hl (le_max_left _ _)⟩

theorem twistedComparison_of_slabIntegral (hRZ : ArtinGalois.SmallRelativeCycleSubdivision.RelZero6) (hSS : TwistedChainSlabIntegral) : HomChgTw := by
  intro K _ _ N X o b hS hT
  obtain ⟨m, hm, hcmp⟩ := latCmp_holds K N b
  have hκ := kap_pos X b
  set κ := Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) with hκdef
  have hN : (0 : ℝ) < N := by exact_mod_cast X.pos
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  refine ⟨min (1 / (4 * N)) (κ / (4 * N * (m : ℝ) ^ 2)), by positivity, ?_⟩
  intro c e ch ch' hc0 hc he0 he hc1 he1 hF hsmT hF' hsm'
  have hc' : (0 : ℝ) < 1 / (4 * N) := by positivity
  have hc'2 : (1 : ℝ) / (4 * N) < 1 / (2 * N) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hec : e ≤ 1 / (4 * N) := (lt_of_lt_of_le he (min_le_left _ _)).le
  have hmc : (m : ℝ) ^ 2 * c < 1 / (4 * N) * κ := by
    have h1 := (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hc (min_le_right _ _))
    have e1 : 1 / (4 * (N : ℝ)) * κ = κ / (4 * N) := by ring
    rw [e1, lt_div_iff₀ (by positivity)]
    nlinarith
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hlen : ∀ z v, twistedNormalizedLength X b z v < c → X.scaleFreeLength z ((m : K) • v) < 1 / (4 * N) := by
    intro z v h
    rw [twistedNormalizedLength_eq'] at h
    rw [scaleFreeLength_nsmul]
    have h2 : ((m : ℝ) ^ 2 * X.scaleFreeLength z v) * κ < 1 / (4 * N) * κ := by
      have := mul_lt_mul_of_pos_left h hm2
      nlinarith
    exact lt_of_mul_lt_mul_right h2 hκ.le
  have hshort : ∀ z, ShortT X b c z → X.Short (1 / (4 * N)) z := by
    rintro z ⟨v, hv0, hlat, hl⟩
    exact ⟨(m : K) • v, smul_ne_zero hm0 hv0, hcmp _ _ hlat, hlen z v hl⟩
  have hshort' : ∀ z, X.Short e z → X.Short (1 / (4 * N)) z := by
    rintro z ⟨v, hv0, hlat, hl⟩
    exact ⟨v, hv0, hlat, lt_of_lt_of_le hl hec⟩
  have hbdc : ∀ s, IsTwistedBoundarySimplex X b c s → X.Bdc (1 / (4 * N)) s := by
    rintro s ⟨a, ha, v, hv0, hlat, hy⟩
    exact ⟨a, ha, (m : K) • v, smul_ne_zero hm0 hv0, hcmp _ _ hlat, fun y hy' => hlen _ v (hy y hy')⟩
  have hbdc' : ∀ s, X.Bdc e s → X.Bdc (1 / (4 * N)) s := by
    rintro s ⟨a, ha, v, hv0, hlat, hy⟩
    exact ⟨a, ha, v, hv0, hlat, fun y hy' => lt_of_lt_of_le (hy y hy') hec⟩
  obtain ⟨hF1, hF2, hF3⟩ := hF
  obtain ⟨hF1', hF2', hF3'⟩ := hF'
  have hsupp : ∀ σ ∈ (ch - ch').support, σ ∈ ch.support ∨ σ ∈ ch'.support := fun σ hσ =>
    Finset.mem_union.1 (Finsupp.support_sub hσ)
  obtain ⟨P, R, hP, hR, hid⟩ := hRZ K N X o (1 / (4 * N)) (ch - ch') hS hc' hc'2
    (fun σ hσ => by
      rcases hsupp σ hσ with h | h
      · exact ⟨(hF1 σ h).1, (hF1 σ h).2, (smallT_iff X b σ (hF1 σ h).1).1 (hsmT σ h)⟩
      · exact ⟨(hF1' σ h).1, (hF1' σ h).2, hsm' σ h⟩)
    (fun e' f hfi hfB => by
      refine (sum_sub_supp ch ch' (fun σ x => x * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1) ^ k.val * f (fun a => σ (e' ▸ k.succAbove a))) (fun _ _ _ => sub_mul _ _ _)).trans ?_
      rw [hF2 e' f hfi (fun t ht => hfB t (hbdc _ ht)), hF2' e' f hfi (fun t ht => hfB t (hbdc' _ ht)), sub_zero])
    (fun D₀ hD₀ f hfc hfi hfs => by
      refine (sum_sub_supp ch ch' (fun σ x => ((x * X.orient o σ : ℤ) : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) (fun _ _ _ => by push_cast; ring)).trans ?_
      rw [hSS K N X o b c ch hS ⟨hF1, hF2, hF3⟩ D₀ hD₀ f hfc hfi (fun z hz => hfs z (hshort z hz)),
        hF3' D₀ hD₀ f hfc hfi (fun z hz => hfs z (hshort' z hz)), sub_self])
  obtain ⟨c₁, hc₁, hgap⟩ := short_gap X (R.support.biUnion fun σ => Finset.univ.image σ) (B := 1 / (2 * (N : ℝ)))
    (fun z hz => by
      obtain ⟨σ, hσ, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hR σ hσ).2.2.2 i)
  refine ⟨c₁, P, R, hc₁, hP, fun σ hσ => ⟨(hR σ hσ).1, (hR σ hσ).2.1, (hR σ hσ).2.2.1, fun i =>
    hgap _ (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩)⟩, fun f hf => ?_⟩
  have h1 := hid f hf
  unfold ArtinGalois.RelativeCycleDegree.chainPairing ArtinGalois.RelativeCycleDegree.boundaryPairing at h1
  have h2 := sum_sub_supp ch ch' (fun σ x => (x : ℂ) * f σ) (fun _ _ _ => by push_cast; ring)
  rw [h2] at h1
  linear_combination h1

end ArtinGaloisProofs.v6_cov
