import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.HadamardMixedLabels
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.HadamardGeneralField
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble ArtinGaloisProofs.IntegralChainIndependence

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem transport (X Y : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι)
    (hΦ : Y.Φ = X.Φ) (hU : Y.U = X.U) (hpo : HEq p o) (e : ℝ) (ch' : (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ)
    (L' : Y.Z → GL (Fin N) K) (hQ : Pkg Y p e ch' L') :
    ∃ (ch'' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L'' : X.Z → GL (Fin N) K),
      Pkg X o e ch'' L'' ∧ labelSimplexChain Y L' ch' = labelSimplexChain X L'' ch'' := by
  rcases X with ⟨pos, Φ, typ, k, anti, crit, d, ξ, hw, U, opn, cptU, neat, q, q', b₀, b₂⟩
  rcases Y with ⟨pos', Φ', typ', k', anti', crit', d', ξ', hw', U', opn', cptU', obj576, q2, q2', b₀', b₂'⟩
  change Φ' = Φ at hΦ
  subst hΦ
  change U' = U at hU
  subst hU
  obtain rfl := eq_of_heq hpo
  exact ⟨ch', L', hQ, rfl⟩

theorem smallTwistedCoverOfRelZero_holds : SmallTwistedCoverOfRelZero := by
  unfold SmallTwistedCoverOfRelZero ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelSmallConst
  intro hG hC K _ _ N X Y o p b hΦ hpo hX hY hT hU
  obtain ⟨m, hm, hcmp⟩ := hC K N b
  obtain ⟨c₀, hc₀, hgeo⟩ := hG K N X o b hX hT
  have hκ0 := kap_pos X b
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min c₀ (Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) / (4 * (m : ℝ) ^ 2)),
    lt_min hc₀ (by positivity), ?_⟩
  intro c e ch ch' L L' hc he hP hQ A _ d hcob hns hinv
  obtain ⟨ch'', L'', hQ'', heq⟩ := transport X Y o p hΦ hU hpo e ch' L' hQ
  rw [heq]
  obtain ⟨hc0, hc1, hF, hsmT, hLT⟩ := hP
  obtain ⟨he0, he1, hF', hsm', hL'⟩ := hQ''
  have hcκ : 2 * ((m : ℝ) ^ 2 * c) < Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
    have h1 := (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hc (min_le_right _ _))
    nlinarith
  rw [integ_labelSimplexChain_eq_ev L'' ch'' (fun σ h => hF'.1 σ h), integ_labelSimplexChain_eq_ev L ch (fun σ h => hF.1 σ h)]
  obtain ⟨c₁, P, R, hc₁, hPs, hRs, hid⟩ := hgeo c e ch ch'' hc0 (lt_of_lt_of_le hc (min_le_left _ _)) he0
    (lt_of_lt_of_le he (min_le_left _ _)) hc1 he1 hF hsmT hF' hsm'
  rw [← ArtinGaloisProofs.z4ind5.chain_eq4 hinv hns hcob ArtinGalois.HomologousChainsHadamardShortVectors.hadamardShortLatticeVectorsAtPoint_holds hX hc₁ hL' ch ch'' P R hPs hRs hid]
  exact eval_twistedChain_labelling_indep hinv hns hcob b hLT.1 hL'.1 o c ch hF hsmT
    (fun t hg hs hb l hl => no_span_mix ArtinGalois.HomologousChainsHadamardShortVectors.hadamardShortLatticeVectorsAtPoint_holds hX b hT hm hcmp hcκ hLT hL' t hg hs hb l hl)

end ArtinGaloisProofs.TwistedSlabComparison
