import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.HomologousChains
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.SmallRemainder
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.LabellingChangeSmallRemainder
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_hom
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem short_below (X : Setup K N) {b : ℝ} {d : ℕ} (R : (Fin d → X.Z) →₀ ℤ)
    (h : ∀ σ ∈ R.support, ∀ i, X.Short b (σ i)) :
    ∃ c : ℝ, c < b ∧ ∀ σ ∈ R.support, ∀ i, X.Short c (σ i) := by
  have h1 : ∀ᶠ c in nhdsWithin b (Set.Iio b), ∀ σ ∈ R.support, ∀ i, X.Short c (σ i) := by
    rw [Finset.eventually_all]
    intro σ hσ
    rw [Filter.eventually_all]
    intro i
    obtain ⟨v, hv, hl, hy⟩ := h σ hσ i
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy)] with c hc
    exact ⟨v, hv, hl, hc⟩
  have h2 : ∀ᶠ c in nhdsWithin b (Set.Iio b), c < b := self_mem_nhdsWithin
  exact (h2.and h1).exists

theorem rem_below (X : Setup K N) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (h : ArtinGalois.SmallRelativeCycleSubdivision.Rem X R) :
    ∃ c : ℝ, c < 1 / (2 * (N : ℝ)) ∧ ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧
      ArtinGalois.FactorFourRemainder.Small4 X σ ∧ ∀ i, X.Short c (σ i) := by
  obtain ⟨c, hc, hR⟩ := short_below X R fun σ hσ => (h σ hσ).2.2.2
  exact ⟨c, hc, fun σ hσ => ⟨(h σ hσ).1, (h σ hσ).2.1, (h σ hσ).2.2.1, hR σ hσ⟩⟩

theorem homChg6_of (h : ArtinGalois.SmallRelativeCycleSubdivision.RelZero6) : ArtinGalois.SmallRelativeCycleSubdivision.HomChgZ6 := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.HomChgZ6
  intro K _ _ N X o c ch c₁ ch' hs hc hc2 hf hsm _ hle hf₁ hsm'
  have hf' := ArtinGaloisProofs.HomologyChange.isFund_mono X o hle ch' hf₁
  have hsupp : ∀ σ ∈ (ch - ch').support, σ ∈ ch.support ∨ σ ∈ ch'.support := by
    intro σ hσ
    have := Finsupp.support_sub hσ
    simpa [Finset.mem_union] using this
  obtain ⟨P, R, hP, hR, hPR⟩ := h K N X o c (ch - ch') hs hc hc2
    (by
      intro σ hσ
      rcases hsupp σ hσ with h1 | h1
      · exact ⟨(hf.1 σ h1).1, (hf.1 σ h1).2, hsm σ h1⟩
      · exact ⟨(hf'.1 σ h1).1, (hf'.1 σ h1).2, hsm' σ h1⟩)
    (by
      intro e f hinv hb
      have h1 := hf.2.1 e f hinv hb
      have h2 := hf'.2.1 e f hinv hb
      have := ArtinGaloisProofs.HomologyChange.sum_sub (γ := ℤ) ch ch' (fun σ => ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)))
      simp only [Int.cast_id] at this
      rw [this, h1, h2, sub_zero])
    (by
      intro D₀ hD f hcont hinv hsh
      have h1 := hf.2.2 D₀ hD f hcont hinv hsh
      have h2 := hf'.2.2 D₀ hD f hcont hinv hsh
      have := ArtinGaloisProofs.HomologyChange.sum_sub (γ := ℂ) ch ch' (fun σ => (X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)))
      have e1 : ∀ A : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ,
          ∑ σ ∈ A.support, ((A σ * X.orient o σ : ℤ) : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
          ∑ σ ∈ A.support, (A σ : ℂ) * ((X.orient o σ : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) := by
        intro A
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        push_cast; ring
      rw [e1, this, ← e1, ← e1, h1, h2, sub_self])
  refine ⟨P, R, hP, hR, fun f hinv => ?_⟩
  have h1 := hPR f hinv
  have h2 := ArtinGaloisProofs.HomologyChange.sum_sub (γ := ℂ) ch ch' f
  simp only [chainPairing] at h1 ⊢
  rw [h2] at h1
  linear_combination h1

open ArtinGalois.FundamentalChainRealization ArtinGaloisProofs.IntegralChainIndependence ArtinGaloisProofs.z4ind5 in
theorem indep6_of (hZ : ArtinGalois.SmallRelativeCycleSubdivision.HomChgZ6) (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) : ArtinGalois.OneLevelIndependence.Indep := by
  unfold ArtinGalois.OneLevelIndependence.Indep
  intro K _ _ N X o c c' ch ch' L L' hS hp hp' A _ d hcob hns hinv
  obtain ⟨hc0, hc1, hF, hsm, hL⟩ := hp
  obtain ⟨hc0', hc1', hF', hsm', hL'⟩ := hp'
  rw [integ_labelSimplexChain_eq_ev L' ch' (fun σ h => hF'.1 σ h), integ_labelSimplexChain_eq_ev L ch (fun σ h => hF.1 σ h)]
  rcases le_total c' c with hle | hle
  · obtain ⟨P, R, hP, hR, hid⟩ := hZ K N X o c ch c' ch' hS hc0 hc1 hF hsm hc0' hle hF' hsm'
    obtain ⟨b, hb, hR⟩ := rem_below X R hR
    rw [chain_eq4 hinv hns hcob hH hS hb hL ch ch' P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c' hc1' ch' hF' hsm'
  · obtain ⟨P, R, hP, hR, hid⟩ := hZ K N X o c' ch' c ch hS hc0' hc1' hF' hsm' hc0 hle hF hsm
    obtain ⟨b, hb, hR⟩ := rem_below X R hR
    rw [chain_eq4 hinv hns hcob hH hS hb hL' ch' ch P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c hc1 ch hF hsm

open ArtinGaloisProofs.LabelChange ArtinGaloisProofs.LabelChangeShort in
theorem labelChange_of_homChange (h : ArtinGalois.SmallRelativeCycleSubdivision.HomChgZ6) (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) : ArtinGalois.LabelledCapChange.LabelledCapsHomologous := by
  unfold ArtinGalois.LabelledCapChange.LabelledCapsHomologous
  intro K _ _ N X o c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm'
  obtain ⟨P₀, R₀, hP₀, hR₀', hid₀⟩ := h ↥K N X o c ch c₁ ch' hS hc hcN hF hsm hc₁ hc₁c hF' hsm'
  obtain ⟨c₂, hc₂, hR₀⟩ := rem_below X R₀ hR₀'
  let b : VCh X := ∑ σ ∈ R₀.support, Finsupp.single ((List.ofFn fun i => L (σ i)).drop X.q, (X.tag σ).out)
      ((R₀ σ : ℂ) • dRγ X ϑ ((List.ofFn fun i => L (σ i)).take (X.q + 1)) (X.tag σ).out)
  let w : VCh X := if X.q + 1 ≤ Fintype.card X.ι then ∑ τ ∈ P₀.support,
      Finsupp.single ((List.ofFn fun i => L (τ i)).drop X.q, (X.tag τ).out)
        (((P₀ τ : ℂ) * (-1) ^ X.q) • dRγ X ϑ ((List.ofFn fun i => L (τ i)).take (X.q + 1)) (X.tag τ).out) else 0
  refine ⟨w, b, ?_, fun F hFi => ?_⟩
  · intro x hx
    obtain ⟨σ, hσ, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx')]
    obtain ⟨h1, h2, h3, h4⟩ := hR₀ σ hσ
    exact not_spans_drop_of_short_of_small_four X hH hc₂ hL hS σ ⟨h1, h2⟩ h3 h4 X.q
  · let f : (Fin (Fintype.card X.ι) → X.Z) → ℂ := fun σ => if Good X σ then Phi X F L ϑ σ else 0
    have hfi : ∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ := by
      intro g σ
      by_cases hg : Good X σ
      · simp only [f]; rw [if_pos ((good_tr σ g).2 hg), if_pos hg, phi_tr hFi hL hϑ σ hg g]
      · simp only [f]; rw [if_neg (mt (good_tr σ g).1 hg), if_neg hg]
    have e := hid₀ f hfi
    simp only [chainPairing, boundaryPairing] at e
    rw [evV_capV_labelSimplexChain, evV_capV_labelSimplexChain]
    have hch : ∑ σ ∈ ch.support, (ch σ : ℂ) * Phi X F L ϑ σ = ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ :=
      Finset.sum_congr rfl fun σ hσ => by simp only [f]; rw [if_pos (show Good X σ from hF.1 σ hσ)]
    have hch' : ∑ σ ∈ ch'.support, (ch' σ : ℂ) * Phi X F L ϑ σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ :=
      Finset.sum_congr rfl fun σ hσ => by simp only [f]; rw [if_pos (show Good X σ from hF'.1 σ hσ)]
    have rR : ∑ σ ∈ R₀.support, (R₀ σ : ℂ) * f σ = evV X F b := by
      simp only [b]
      rw [vectorChainEval_map_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      obtain ⟨h1, h2, _, _⟩ := hR₀ σ hσ
      simp only [f]
      rw [if_pos (show Good X σ from ⟨h1, h2⟩), vectorChainEval_single_eq, map_smul, smul_eq_mul]
      rfl
    have hface : ∀ τ ∈ P₀.support, ∀ k : Fin (Fintype.card X.ι + 1),
        f (fun i => τ (k.succAbove i)) = Phi X F L ϑ (fun i => τ (k.succAbove i)) := by
      intro τ hτ k
      simp only [f]
      rw [if_pos (show Good X (fun i => τ (k.succAbove i)) from
        ⟨fun i => (hP₀ τ hτ).1 _, fun i j => (hP₀ τ hτ).2 _ _⟩)]
    have rP : ∑ τ ∈ P₀.support, (P₀ τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
        (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) = evV X F (bdV X w) := by
      simp only [w]
      split_ifs with hq
      · rw [vectorChainBoundary_map_sum, vectorChainEval_map_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [vectorChainEval_boundary_single_smul, Finset.sum_congr rfl fun k _ => by rw [hface τ hτ k],
          phi_faces hϑ hq τ (hP₀ τ hτ)]
        ring
      · rw [show bdV X (0 : VCh X) = 0 from Finsupp.sum_zero_index, vectorChainEval_map_zero]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        rw [Finset.sum_eq_zero fun k _ => by rw [hface τ hτ k, phi_low (by omega), mul_zero], mul_zero]
    rw [hch, hch', e, rP, rR]

end ArtinGaloisProofs.v6_hom

theorem ArtinGalois.SmallRelativeCycleSubdivision.homotopyChangeOfSubdivRelZero_holds : ArtinGalois.SmallRelativeCycleSubdivision.HomotopyChangeOfSubdivRelZero := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.HomotopyChangeOfSubdivRelZero
  exact ArtinGaloisProofs.v6_hom.homChg6_of

theorem ArtinGalois.SmallRelativeCycleSubdivision.indep6J_holds : ArtinGalois.SmallRelativeCycleSubdivision.Indep6J := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.Indep6J
  exact ArtinGaloisProofs.v6_hom.indep6_of

theorem ArtinGalois.SmallRelativeCycleSubdivision.labelChangeOfSubdivHomotopy_holds : ArtinGalois.SmallRelativeCycleSubdivision.LabelChangeOfSubdivHomotopy := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.LabelChangeOfSubdivHomotopy
  exact ArtinGaloisProofs.v6_hom.labelChange_of_homChange
