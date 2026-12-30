import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble ArtinGaloisProofs.IntegralChainIndependence

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {A : Type} [AddCommGroup A]
  {θ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A}
  (hinv : ∀ γ t a, ∀ v ∈ X.U, θ (t.map (γ * ·)) (iK K N γ * a * v) = θ t a)
  (hns : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → θ t = 0)

include hinv in
theorem pval_translate_of_equivariant {L L' : X.Z → GL (Fin N) K} (hL : ∀ g z, z.1 ∈ X.cone → L (X.vertexAction₂ g z) = g * L z)
    (hL' : ∀ g z, z.1 ∈ X.cone → L' (X.vertexAction₂ g z) = g * L' z) {d : ℕ} (g : GL (Fin N) K)
    (σ : Fin d → X.Z) : prismValueOnSmallTuple X θ L L' (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = prismValueOnSmallTuple X θ L L' σ := by
  unfold prismValueOnSmallTuple
  by_cases hg : Good X σ ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ
  · rw [if_pos ⟨(good_tr X σ g).2 hg.1, (small_tr X σ g).2 hg.2⟩, if_pos hg]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp [prism]
    · rw [tag_tr X hd, show (List.ofFn fun i => (L (ArtinGalois.SmallTriangulationOrientation.tr X g σ i), L' (ArtinGalois.SmallTriangulationOrientation.tr X g σ i))) =
          (List.ofFn fun i => (L (σ i), L' (σ i))).map (fun p => (g * p.1, g * p.2)) by
        rw [List.map_ofFn]; congr 1; funext i
        exact Prod.ext (hL g (σ i) (hg.1.1 i)) (hL' g (σ i) (hg.1.1 i))]
      exact prism_map (g * ·) _ _ (fun u => inv_out X θ hinv g u _) _
  · rw [if_neg (by rwa [good_tr, small_tr]), if_neg hg]

variable (hcob : ArtinSoluble.Z.K.cob θ = 0)

include hinv hns hcob in
theorem eval_twistedChain_labelling_indep (b : FiniteAdelicGeneralLinear₂ K N) {L L' : X.Z → GL (Fin N) K} (hL : ∀ g z, z.1 ∈ X.cone → L (X.vertexAction₂ g z) = g * L z)
    (hL' : ∀ g z, z.1 ∈ X.cone → L' (X.vertexAction₂ g z) = g * L' z)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hF : IsFundT X b o c ch)
    (hsm : ∀ σ ∈ ch.support, SmallT X b σ)
    (hmix : ∀ t : Fin (Fintype.card X.ι - 1) → X.Z, Good X t → ArtinGalois.SmallTriangulationOrientation.Small X t →
      IsTwistedBoundarySimplex X b c (Finset.univ.image t) → ∀ l : List (GL (Fin N) K),
      (∀ γ ∈ l, ∃ i, γ = L (t i) ∨ γ = L' (t i)) → ¬ ArtinSoluble.L.Op.Spans l) :
    ev (lval X θ L') ch = ev (lval X θ L) ch := by
  obtain ⟨hF1, hF2, -⟩ := hF
  have hsm' : ∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ := fun σ hσ =>
    (smallT_iff X b σ (hF1 σ hσ).1).1 (hsm σ hσ)
  show Finsupp.linearCombination ℤ (lval X θ L') ch = Finsupp.linearCombination ℤ (lval X θ L) ch
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card X.ι) with hn | hn
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have h0 : ∀ M : X.Z → GL (Fin N) K, lval X θ M σ = 0 := fun M => by
      have : (List.ofFn fun i => M (σ i)) = [] := List.ofFn_eq_nil_iff.2 hn
      unfold lval
      rw [this, hns [] (ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos)]
      split_ifs <;> rfl
    simp only [h0]
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  have hcyc := ArtinGaloisProofs.StokesLabels.comb_zero ch.support ch (fun σ k a => σ (e ▸ k.succAbove a)) (prismValueOnSmallTuple X θ L L')
    fun a ha => hF2 e (fun τ => if prismValueOnSmallTuple X θ L L' τ = a then 1 else 0)
      (fun g t => by
        have := pval_translate_of_equivariant (θ := θ) hinv hL hL' g t
        unfold ArtinGalois.SmallTriangulationOrientation.tr at this
        simp only [this])
      (fun t hb => by
        suffices h : prismValueOnSmallTuple X θ L L' t = 0 by simp only [h, if_neg (Ne.symm ha)]
        unfold prismValueOnSmallTuple
        split_ifs with hg
        · refine prism_zero _ _ fun u hu => ?_
          rw [hns u (hmix t hg.1 hg.2 hb u fun γ hγ => ?_)]
          · rfl
          · rcases hu γ hγ with h | h <;> rw [List.map_ofFn] at h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
            · exact ⟨i, Or.inl rfl⟩
            · exact ⟨i, Or.inr rfl⟩
        · rfl)
  have step : ∀ σ ∈ ch.support, ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      ((-1 : ℤ) ^ k.val) • prismValueOnSmallTuple X θ L L' (fun a => σ (e ▸ k.succAbove a)) = lval X θ L' σ - lval X θ L σ := by
    intro σ hσ
    have hG : Good X σ := hF1 σ hσ
    have hk : ∀ k : Fin (Fintype.card X.ι - 1 + 1), prismValueOnSmallTuple X θ L L' (fun a => σ (e ▸ k.succAbove a)) =
        prism (fun u => θ u (X.tag σ).out) (List.ofFn fun a => (L (σ (e ▸ k.succAbove a)), L' (σ (e ▸ k.succAbove a)))) := by
      intro k
      have hg : Good X (fun a => σ (e ▸ k.succAbove a)) ∧ ArtinGalois.SmallTriangulationOrientation.Small X (fun a => σ (e ▸ k.succAbove a)) :=
        ⟨⟨fun i => hG.1 _, fun i j => hG.2 _ _⟩, fun i j v => hsm' σ hσ _ _ v⟩
      simp only [prismValueOnSmallTuple, if_pos hg]
      by_cases hm : Fintype.card X.ι - 1 = 0
      · have h0 : (List.ofFn fun a => (L (σ (e ▸ k.succAbove a)), L' (σ (e ▸ k.succAbove a)))) = [] :=
          List.ofFn_eq_nil_iff.2 hm
        simp only [h0, prism]
      · have htag : X.tag (fun a => σ (e ▸ k.succAbove a)) = X.tag σ := by
          simp only [Setup.tag, dif_pos (Nat.pos_of_ne_zero hm), dif_pos hn]
          exact hG.2 _ _
        rw [htag]
    simp only [hk]
    rw [ArtinGaloisProofs.StokesLabels.cob_face _ e (prism fun u => θ u (X.tag σ).out) (fun i => (L (σ i), L' (σ i)))]
    have h := prism_id (fun u => θ u (X.tag σ).out) (List.ofFn fun i => (L (σ i), L' (σ i)))
    have h0 : ArtinSoluble.Z.K.cob (fun u => θ u (X.tag σ).out) = fun _ => 0 := funext fun s => by rw [cob_eval, hcob]; rfl
    rw [h0, prism_zero _ _ (fun _ _ => rfl), zero_add] at h
    rw [h, List.map_ofFn, List.map_ofFn]
    simp only [lval, if_pos hG, Function.comp_def]
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [step σ hσ, smul_sub]), Finset.sum_sub_distrib, sub_eq_zero] at hcyc
  exact hcyc

end ArtinGaloisProofs.TwistedSlabComparison
