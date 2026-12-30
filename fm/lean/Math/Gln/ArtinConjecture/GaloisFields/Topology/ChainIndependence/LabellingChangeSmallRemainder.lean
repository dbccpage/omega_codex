import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.ShortRemainder
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.LabellingChange
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelChangeShort
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGaloisProofs.LabelChange

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem not_spans_drop_of_short_of_small_four (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) {c : ℝ} (hc : c < 1 / (2 * (N : ℝ))) {L : X.Z → GL (Fin N) K}
    (hL : IsLabelling₂ X L) (hS : X.Std) {d : ℕ} (σ : Fin d → X.Z)
    (hσ : Good X σ) (hsm : ArtinGalois.FactorFourRemainder.Small4 X σ) (hsh : ∀ i, X.Short c (σ i)) (n : ℕ) :
    ¬ ArtinSoluble.L.Op.Spans ((List.ofFn fun i => L (σ i)).drop n) := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 := hsp (Pi.single ⟨0, X.pos⟩ 1) (by simp)
    have := congrFun h0 ⟨0, X.pos⟩
    simp at this
  · set i₀ : Fin d := ⟨0, hd⟩
    let v : Fin d → Fin N → K := fun j => col (L (σ j)) ⟨0, X.pos⟩
    have hN2 : 2 ≤ N := by
      by_contra hN
      have hN1 : N = 1 := by have := X.pos; omega
      subst hN1
      obtain ⟨u, hu0, huin, hulen⟩ := hsh i₀
      obtain ⟨x, hx0, hx⟩ := hH K 1 X (σ i₀) 1 (fun _ => u) hS (hσ.1 i₀) (fun _ => huin)
        (fun _ => lt_trans hulen (lt_of_lt_of_le hc (by norm_num)))
      have h := hx 0
      simp only [dotProduct, Fin.sum_univ_one] at h
      rcases mul_eq_zero.1 h with h | h
      · exact hx0 (funext fun i => by rw [Fin.eq_zero i]; exact h)
      · exact hu0 (funext fun i => by rw [Fin.eq_zero i]; exact h)
    have hc4 : 4 * c < 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hv : ∀ j, Setup.InLat (σ i₀).2.out (v j) ∧ X.scaleFreeLength (σ i₀) (v j) < 1 := by
      intro j
      obtain ⟨_, hin, hmin⟩ := hL.2 (σ j) (hσ.1 j)
      obtain ⟨u, hu0, huin, hulen⟩ := hsh j
      have h1 : X.scaleFreeLength (σ j) (v j) < c := lt_of_le_of_lt (hmin u hu0 huin) hulen
      have h2 := hsm i₀ j (v j)
      refine ⟨?_, by linarith⟩
      rw [hσ.2 i₀ j]; exact hin
    obtain ⟨x, hx0, hx⟩ := hH K N X (σ i₀) d v hS (hσ.1 i₀) (fun j => (hv j).1) (fun j => (hv j).2)
    refine hx0 (hsp x fun γ hγ i hi => ?_)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hγ)
    obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
    exact hx j

end

theorem labelledCapsHomologous_of4 (h : ArtinGalois.FactorFourHomologousChains.HomChgZ4) (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) : ArtinGalois.LabelledCapChange.LabelledCapsHomologous := by
  unfold ArtinGalois.LabelledCapChange.LabelledCapsHomologous
  intro K _ _ N X o c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm'
  obtain ⟨P₀, R₀, hP₀, hR₀, hid₀⟩ := h ↥K N X o c ch c₁ ch' hS hc hcN hF hsm hc₁ hc₁c hF' hsm'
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
    exact not_spans_drop_of_short_of_small_four X hH hcN hL hS σ ⟨h1, h2⟩ h3 h4 X.q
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

end ArtinGaloisProofs.LabelChangeShort

theorem ArtinGalois.FactorFourHomologousChains.labelChangeOfFactorFour_holds : ArtinGalois.FactorFourHomologousChains.LabelChangeOfFactorFour := by
  unfold ArtinGalois.FactorFourHomologousChains.LabelChangeOfFactorFour
  exact ArtinGaloisProofs.LabelChangeShort.labelledCapsHomologous_of4
