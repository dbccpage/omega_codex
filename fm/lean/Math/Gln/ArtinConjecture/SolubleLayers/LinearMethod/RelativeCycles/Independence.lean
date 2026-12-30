import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Independence.RelativeVanishing
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.SmallRemainder
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.LabellingChangeSmallRemainder
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.HadamardGeneralField
noncomputable section
namespace ArtinSoluble.L.FE
open NumberField Matrix MeasureTheory ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization
open scoped Classical

open ArtinGaloisProofs.z4ind5 ArtinGaloisProofs.IntegralChainIndependence in
theorem indep_holds : ArtinGalois.OneLevelIndependence.Indep := by
  have hH := ArtinGalois.HomologousChainsHadamardShortVectors.hadamardShortLatticeVectorsAtPoint_holds
  intro K _ _ N X o c c' ch ch' L L' hS hp hp' A _ d hcob hns hinv
  obtain ⟨hc0, hc1, hF, hsm, hL⟩ := hp
  obtain ⟨hc0', hc1', hF', hsm', hL'⟩ := hp'
  rw [integ_labelSimplexChain_eq_ev L' ch' (fun σ h => hF'.1 σ h), integ_labelSimplexChain_eq_ev L ch (fun σ h => hF.1 σ h)]
  rcases le_total c' c with hle | hle
  · obtain ⟨c₂, hc₂, P, R, hP, hR, hid⟩ := Port.homChg K N X o c ch c' ch' hS hc0 hc1 hF hsm hc0' hle hF' hsm'
    rw [chain_eq4 hinv hns hcob hH hS hc₂ hL ch ch' P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c' hc1' ch' hF' hsm'
  · obtain ⟨c₂, hc₂, P, R, hP, hR, hid⟩ := Port.homChg K N X o c' ch' c ch hS hc0' hc1' hF' hsm' hc0 hle hF hsm
    rw [chain_eq4 hinv hns hcob hH hS hc₂ hL' ch' ch P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c hc1 ch hF hsm

set_option maxHeartbeats 800000 in
open ArtinGaloisProofs.LabelChange ArtinGaloisProofs.LabelChangeShort in
theorem labelledCapsHomologous_holds : ArtinGalois.LabelledCapChange.LabelledCapsHomologous := by
  have hH := ArtinGalois.HomologousChainsHadamardShortVectors.hadamardShortLatticeVectorsAtPoint_holds
  intro K _ _ N X o c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm'
  obtain ⟨c₂, hc₂, P₀, R₀, hP₀, hR₀, hid₀⟩ := Port.homChg ↥K N X o c ch c₁ ch' hS hc hcN hF hsm hc₁ hc₁c hF' hsm'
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


end ArtinSoluble.L.FE
