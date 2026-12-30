import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Majorant
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SmoothSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.AdelicModel
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.VanishingMoments
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.LevelComparison
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

set_option maxHeartbeats 1000000 in
theorem prop44_of (h41 : StLemma41) (hz : StSzCont) (hT : StT) (hA : StAside) (hM : CellMajorantBound) :
    StProp44 := by
  intro n d b₀ b hn hb₀ hb
  obtain ⟨bA', bA'', hbA, hA⟩ := hA n d b₀ b hn hb₀ hb
  obtain ⟨bM', bM'', hbM', hbM, hM⟩ := hM n d b₀ b hn hb₀ hb
  refine ⟨max bA' bM', max bA'' bM'', le_max_of_le_left hbA, fun K ς _ hς => ?_⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hς0 : 0 ≤ ς := by linarith [le_max_right bA' bM']
  obtain ⟨MA, hMA, hA⟩ := hA ς (by linarith [le_max_left bA' bM'])
  obtain ⟨MM, hMM, hM⟩ := hM K ς (by linarith [le_max_right bA' bM'])
  refine ⟨max MA MM, le_max_of_le_left hMA, ?_⟩
  intro F _ _ _ S hd 𝓛 P _ fr pa ψ aA cA cB hψ h43 hcA hcB hI C₀
  classical
  obtain ⟨⟨γ₀, μ, hμ, hI⟩, ϱ', hϱ⟩ := hI
  obtain ⟨c₀, C₁, h41⟩ := h41 F S n 𝓛 fr hn
  rw [hd] at h41
  obtain ⟨e₀, he₀, hG⟩ := gauss_expand ψ hψ
  obtain ⟨E, hT⟩ := hT F S
  rw [hd] at hT
  have hE : 0 ≤ E := by
    obtain ⟨T, -, h1, h2⟩ := hT 1 le_rfl
    linarith
  obtain ⟨CsA, hsA⟩ := hcA.2.1
  obtain ⟨CsB, hsB⟩ := hcB.2.1
  obtain ⟨i₀, hi₀⟩ := exists_i₀ S n CsA
  obtain ⟨CA, hA⟩ := hA F S hd 𝓛 P fr pa aA cA ϱ' h43 hcA hϱ E i₀
  obtain ⟨CM, hCM, hM⟩ := hM F S hd 𝓛 P fr pa cB c₀ C₁ (nrm e₀ * E) hcB h41
  obtain ⟨Cp, hCp, hph⟩ := phase_deriv ψ n K
  obtain ⟨Cl, hCl, hloc⟩ := phase_loc ψ n i₀
  have hc₀ := h41.c₀_pos
  have hC₁ := h41.one_le_C
  have hm1 : 1 ≤ max 1 CsB := le_max_left _ _
  have hCB : 0 ≤ ‖γ₀‖ * Cp * CM := by positivity
  have hcς : 0 ≤ c₀ ^ (ς / 2) := by positivity
  refine ⟨C₁, Cl * (C₁ * max 1 CsB), i₀, |CA| + ‖γ₀‖ * Cp * CM * (1 + c₀ ^ (ς / 2)),
    one_le_mul_of_one_le_of_one_le hCl (one_le_mul_of_one_le_of_one_le hC₁ hm1),
    fun r p h => hi₀ r (hsA _ _ _ _ (isPrimeToExceptionalSet_one) h).2, ?_⟩
  intro D ν Y hD _ hν hνD hY
  have hD1 : 1 ≤ nrm D := one_le_nrm hD.1
  obtain ⟨T, hTg, hT1, hT2⟩ := hT (nrm D) hD1
  have hT0 : T ≠ 0 := by have := hTg.one_le; omega
  have hN : PrimeTo S (D * (T : 𝓞 F) * ν) := (hD.mul hTg).mul hν
  have he1 : 1 ≤ nrm e₀ := one_le_nrm he₀.1
  replace hM := hM (nrm D) T (e₀ * (D * (T : 𝓞 F) * ν)) hD1 hTg
    (hT2.trans (by gcongr; exact le_mul_of_one_le_left hE he1)) (he₀.mul hN).1
    (nrm_N_le hd hνD hT2 hE)
  choose gh hgh1 hgh2 hgh3 using fun i : InvertibleFrameVectorIndex fr =>
    hG n ((fr.c i.1)⁻¹ * fr.c' i.1) D ν T i.2 (h41.β_symm _ i.1.2) hD.1 hT0
  set t : InvertibleFrameVectorIndex fr → P → ℂ := fun i p => ϱ' T * γ₀ * ((nrm (D * (T : 𝓞 F) * ν) : ℂ) ^ n)⁻¹ *
    (μ i.1 i.2 * (finiteAbsOutside S (fr.c i.1).det ^ (-(1 / 2) : ℝ) : ℝ) * cB i.1 T (-(fr.c i.1 *ᵥ i.2)) p)
    with ht
  set ph : InvertibleFrameVectorIndex fr → Rn S n → ℂ := fun i => phase ψ ((fr.c i.1)⁻¹ * fr.c' i.1) i.2 T with hphd
  set small : InvertibleFrameVectorIndex fr → Prop := fun i => htδ (fr.c i.1) ≤ Y with hsmall
  have hfin := finite_theta S n ν (C₁ * Y)
  have hw : ∀ Λ p₀, 2 ≤ Λ → pa.parameterSizeBound p₀ ≤ Λ → ∃ w : InvertibleFrameVectorIndex fr → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      ∑' i, w i ≤ ‖γ₀‖ * Cp * CM * Λ ^ MM * nrm D ^ bM'' ∧ ∀ i p, pa.parameterSizeBound p ≤ Λ →
      (∃ θ, gh i θ ≠ 0) → (∀ k ≤ K, ∀ x : Rn S n, ‖x.1‖ ≤ Λ →
        ‖t i p‖ * ‖iteratedFDeriv ℝ k (fun x₁ => ph i (x₁, x.2)) x.1‖ ≤ w i) ∧ ‖t i p‖ ≤ w i ∧
        (¬small i → ‖t i p‖ ≤ c₀ ^ (ς / 2) * Y ^ (-ς / 2) * w i) := by
    intro Λ p₀ hΛ hp₀
    obtain ⟨w, h0, hs, hB, hw⟩ := hM Λ p₀ hΛ hp₀
    refine ⟨fun i => ‖γ₀‖ * Cp * w i, fun i => by have := h0 i; positivity, hs.mul_left _, ?_, ?_⟩
    · rw [tsum_mul_left, mul_assoc (‖γ₀‖ * Cp), mul_assoc (‖γ₀‖ * Cp)]; gcongr
    rintro i p hp ⟨θ, hθ⟩
    obtain ⟨R, hR, hβ, hy, hb⟩ := hw i p hp (hgh1 i θ hθ).2
    have hU : 1 ≤ (Λ * R) ^ K := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hR)
    have hϱT := (hϱ T hTg).1
    rw [hd] at hϱT
    have h1 : ‖t i p‖ * (Cp * (Λ * R) ^ K) ≤ _ := term_bound (g := γ₀) hϱT (hμ i.1 i.2)
      (one_le_nrm hN.1) (Real.rpow_nonneg (h41.abs_finite_det _ i.1.2).1.le _) rfl (by linarith : 0 ≤ Cp)
      hb (by linarith)
    have hw0 : 0 ≤ ‖γ₀‖ * Cp * w i := by have := h0 i; positivity
    have h2 : (htδ (fr.c i.1) / c₀) ^ (-ς / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      ((one_le_div hc₀).2 (h41.δ_ge _ i.1.2)) (by linarith)
    have h3 := h1.trans (mul_le_of_le_one_left hw0 h2)
    have h4 : ‖t i p‖ ≤ ‖t i p‖ * (Cp * (Λ * R) ^ K) :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hCp hU)
    refine ⟨fun k hk x hx => le_trans ?_ h3, h4.trans h3, fun hi => h4.trans (h1.trans ?_)⟩
    · exact mul_le_mul_of_nonneg_left (hph _ _ T Λ R (by linarith) hR hβ hy k hk x hx) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (tail_fac hc₀ (by linarith) (le_of_lt (not_le.1 hi)) hς0) hw0
  obtain ⟨hG1, hG2, hG3⟩ := asm_smooth K (hz F n P pa).1 small gh t ph
    (fun Λ => ‖γ₀‖ * Cp * CM * Λ ^ MM * nrm D ^ bM'') hgh2
    (fun i => continuous_const.mul (continuous_const.mul (hcB.1 _ T _ hTg)))
    (fun i => continuous_phase ψ _ _ T) (fun i x₂ => contDiff_phase ψ _ _ T K x₂)
    (fun Λ p₀ hΛ hp₀ => by
      obtain ⟨w, h0, hs, hB, hw⟩ := hw Λ p₀ hΛ hp₀
      exact ⟨w, h0, hs, hB, fun i p hp hi => (hw i p hp hi).1⟩)
  refine ⟨hfin.toFinset, truncatedCharacterSeries small gh t ph, fun θ hθ => ?_, fun θ _ => hG1 θ,
    fun θ _ => hG2 θ, fun Λ p hΛ hp ζ hζ => ?_, fun Λ p hΛ hp => ?_,
    fun θ hθ => hfin.mem_toFinset.1 hθ, fun θ _ x₁ p x₂ hx₂ x₂' hx₂' hxx => ?_⟩
  · obtain ⟨β, -, h, -⟩ := hfin.mem_toFinset.1 hθ
    exact isOfFinOrder_of_den_le h
  ·
    obtain ⟨w, h0, hs, hB, hw⟩ := hw Λ p hΛ hp
    have hfi : ∀ i : InvertibleFrameVectorIndex fr, {θ | gh i θ ≠ 0}.Finite := fun i =>
      (finite_theta S n ν _).subset fun θ hθ =>
        ⟨_, h41.β_symm _ i.1.2, (hgh1 i θ hθ).1, le_rfl⟩
    have hnorm : ∀ i θ, gh i θ ≠ 0 → ‖θ ζ‖ = 1 := fun i θ hθ => by
      obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (den_ne_bot S ((ν : F) • ((fr.c i.1)⁻¹ * fr.c' i.1)))
      exact norm_char_of_mem_cond hm0 ((hgh1 i θ hθ).1 hm) ζ
    have htail := asm_tail small gh t ph hgh2 (fun i x => norm_phase ψ _ _ T x) hfin.toFinset
      (fun θ => θ ζ) (fun i => ∑ θ ∈ (hfi i).toFinset, θ ζ * gh i θ)
      (emb S fun i => (ζ i : F) / D) p w (c₀ ^ (ς / 2) * Y ^ (-ς / 2)) (by positivity) h0 hs
      (fun i hi => (hw i p hp hi).2)
      (fun i => by
        refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq ?_) (hgh2 i (hfi i).toFinset))
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [norm_mul, hnorm i θ ((hfi i).mem_toFinset.1 hθ), one_mul])
      (fun i hi => by
        obtain ⟨θ, hθ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        exact ⟨θ, (hfi i).mem_toFinset.1 hθ⟩)
      (fun i hi => by
        refine Finset.sum_subset (fun θ hθ => hfin.mem_toFinset.2 ⟨_, h41.β_symm _ i.1.2,
          (hgh1 i θ ((hfi i).mem_toFinset.1 hθ)).1, (h41.den_le _ i.1.2).trans (by gcongr)⟩)
          fun θ _ hθ => ?_
        have : gh i θ = 0 := by
          by_contra h; exact hθ ((hfi i).mem_toFinset.2 h)
        rw [this, mul_zero])
    have hAs := hA D ν T hD hν hνD hTg hT1 hT2 Λ p hΛ hp ζ hζ
    rw [hI T _ _ p hTg hN, ← tsum_mul_left] at hAs
    have heq : ∀ i : InvertibleFrameVectorIndex fr, ϱ' T * (γ₀ * gauss ψ ((fr.c i.1)⁻¹ * fr.c' i.1)
        (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) i.2 *
          (μ i.1 i.2 * (finiteAbsOutside S (fr.c i.1).det ^ (-(1 / 2) : ℝ) : ℝ) *
            cB i.1 T (-(fr.c i.1 *ᵥ i.2)) p)) = t i p * ph i (emb S fun i => (ζ i : F) / D) *
            ∑ θ ∈ (hfi i).toFinset, θ ζ * gh i θ := fun i => by
      rw [hgh3 i (hfi i).toFinset (fun θ hθ => (hfi i).mem_toFinset.2 hθ) ζ]
      simp only [ht, hphd, phase_emb]
      ring
    rw [tsum_congr heq] at hAs
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _) (final_a (by linarith) hD1
      (by positivity) hCB hcς (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
      (le_max_right _ _) hAs (htail.trans ?_))
    gcongr
  ·
    obtain ⟨Bd, h1, h2⟩ := hG3 hfin.toFinset Λ p hΛ hp
    exact ⟨Bd, fun θ _ k hk x hx => h1 θ k hk x hx.1, h2.trans
      (final_b (by linarith) hD1 hCB hcς (le_max_right _ _) (le_max_right _ _))⟩
  ·
    refine tsum_congr fun i => ?_
    by_cases hi : small i
    swap
    · simp [hi]
    by_cases h0 : cB i.1 T (-(fr.c i.1 *ᵥ i.2)) p = 0
    · simp [ht, h0]
    congr 1
    have hδ : C₁ * htδ (fr.c i.1) ≤ C₁ * Y := by gcongr
    have hCY : 0 < C₁ * Y := by positivity
    refine hloc _ _ T (C₁ * Y * max 1 CsB) hTg (by positivity) (fun v hv j k => ?_)
      (fun v hv j => ?_) x₁ x₂ hx₂ x₂' hx₂' fun j v => (hxx j v).trans (le_of_eq ?_)
    · exact ((h41.at_S _ i.1.2 v hv j k).1.trans hδ).trans (le_mul_of_one_le_right hCY.le hm1)
    · exact absValue_le_mul_of_mulVec_le v _ i.1.2 _ hCY.le (by linarith)
        (fun j k => (h41.at_S _ i.1.2 v hv j k).2.trans hδ)
        (fun j => ((hsB _ _ _ _ hTg h0).2 v hv j).trans (le_max_right _ _)) j
    · congr 1; ring
end CellEstimates
end
end
section
namespace CellEstimates

theorem prop44 (h41 : StLemma41) (hc : StCount) (hz : StSzCont) : StProp44 :=
  prop44_of h41 hz stT (aside' h41) (maj hc)
end CellEstimates
end
section
namespace CellEstimates
theorem section4 : CellEstimateTheorem :=
  section4_of szCont dirichlet (lemma42 lemma41 szCont) (prop44 lemma41 (stCount lemma41) szCont)
    (step1 dirichlet) step2
end CellEstimates
end
