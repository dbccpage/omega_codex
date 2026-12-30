import Gln.ArtinConjecture.GaloisFields.Topology.LabelledChains.LabelValues
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StokesLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

theorem stokes_of (hB : BoundarySimplexLabelsNotSpanning) : LabelledChainStokes := by
  intro K _ _ N X o c ch L hstd hpk h W hW A _ cc hns hinv
  obtain ⟨hc0, hc1, hF, hsm, hL⟩ := hpk
  obtain ⟨hF1, hF2, -⟩ := hF
  rw [integ_translate_labelSimplexChain]
  by_cases hn : Fintype.card X.ι = 0
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : (List.ofFn fun i => L (σ i)) = [] := List.ofFn_eq_nil_iff.2 hn
    rw [h0]; simp [ArtinSoluble.Z.K.cob]
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  let Orb : (Fin (Fintype.card X.ι - 1) → X.Z) → Prop := fun τ =>
    ∃ g : GL (Fin N) K, ∃ σ ∈ ch.support, ∃ k : Fin (Fintype.card X.ι - 1 + 1),
      τ = fun a => X.vertexAction₂ g (σ (e ▸ k.succAbove a))
  let F : (Fin (Fintype.card X.ι - 1) → X.Z) → A := fun τ => if Orb τ then val X L h cc τ else 0
  have hcone : ∀ σ ∈ ch.support, ∀ (k : Fin (Fintype.card X.ι - 1 + 1)) (a : Fin (Fintype.card X.ι - 1)),
      (σ (e ▸ k.succAbove a)).1 ∈ X.cone := fun σ hσ k a => (hF1 σ hσ).1 _
  have hface : ∀ σ ∈ ch.support, ∀ k : Fin (Fintype.card X.ι - 1 + 1),
      F (fun a => σ (e ▸ k.succAbove a)) = val X L h cc (fun a => σ (e ▸ k.succAbove a)) := by
    intro σ hσ k
    have hO : Orb (fun a => σ (e ▸ k.succAbove a)) := ⟨1, σ, hσ, k, by funext a; rw [vertexAction_one₂]⟩
    simp only [F, if_pos hO]
  have step1 : ∀ σ ∈ ch.support, ch σ • ArtinSoluble.Z.K.cob cc (List.ofFn fun i => L (σ i)) ((X.tag σ).out * h) =
      ch σ • ∑ k : Fin (Fintype.card X.ι - 1 + 1), ((-1 : ℤ) ^ k.val) • F (fun a => σ (e ▸ k.succAbove a)) := by
    intro σ hσ
    congr 1
    rw [← cob_face _ e cc (fun i => L (σ i)), Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, hface σ hσ k]
    congr 1
    unfold val
    by_cases hm : Fintype.card X.ι - 1 = 0
    · have h0 : (List.ofFn fun a => L (σ (e ▸ k.succAbove a))) = [] := List.ofFn_eq_nil_iff.2 hm
      rw [h0, hns [] (not_spans_nil X.pos)]
      rfl
    · have htag : X.tag (fun a => σ (e ▸ k.succAbove a)) = X.tag σ := by
        simp only [Setup.tag, dif_pos (Nat.pos_of_ne_zero hm), dif_pos (show 0 < Fintype.card X.ι by omega)]
        exact (hF1 σ hσ).2 _ _
      rw [htag]
  have hinvF : ∀ (g : GL (Fin N) K) (τ : Fin (Fintype.card X.ι - 1) → X.Z),
      F (fun a => X.vertexAction₂ g (τ a)) = F τ := by
    intro g τ
    by_cases hO : Orb τ
    · obtain ⟨g', σ, hσ, k, rfl⟩ := hO
      have hO' : Orb (fun a => X.vertexAction₂ g (X.vertexAction₂ g' (σ (e ▸ k.succAbove a)))) :=
        ⟨g * g', σ, hσ, k, by funext a; rw [vertexAction_vertexAction]⟩
      have hO'' : Orb (fun a => X.vertexAction₂ g' (σ (e ▸ k.succAbove a))) := ⟨g', σ, hσ, k, rfl⟩
      simp only [F, if_pos hO', if_pos hO'']
      rw [show (fun a => X.vertexAction₂ g (X.vertexAction₂ g' (σ (e ▸ k.succAbove a)))) =
          fun a => X.vertexAction₂ (g * g') (σ (e ▸ k.succAbove a)) by funext a; rw [vertexAction_vertexAction]]
      rw [val_tr X L h W hW cc hns hinv hL _ (hcone σ hσ k) (g * g'),
        val_tr X L h W hW cc hns hinv hL _ (hcone σ hσ k) g']
    · have hO' : ¬ Orb (fun a => X.vertexAction₂ g (τ a)) := by
        rintro ⟨g', σ, hσ, k, hτ⟩
        apply hO
        refine ⟨g⁻¹ * g', σ, hσ, k, ?_⟩
        funext a
        have h1 := congrFun hτ a
        rw [← vertexAction_vertexAction, ← h1, vertexAction_vertexAction, inv_mul_cancel, vertexAction_one₂]
      simp only [F, if_neg hO, if_neg hO']
  have hvan : ∀ τ : Fin (Fintype.card X.ι - 1) → X.Z, X.Bdc c (Finset.univ.image τ) → F τ = 0 := by
    intro τ hb
    by_cases hO : Orb τ
    · obtain ⟨g, σ, hσ, k, rfl⟩ := hO
      have hO' : Orb (fun a => X.vertexAction₂ g (σ (e ▸ k.succAbove a))) := ⟨g, σ, hσ, k, rfl⟩
      simp only [F, if_pos hO']
      rw [val_tr X L h W hW cc hns hinv hL _ (hcone σ hσ k) g]
      unfold val
      rw [hns _ (hB K N X c L (fun a => σ (e ▸ k.succAbove a)) g hstd hc0 hc1 hL (hcone σ hσ k)
        (fun i j => (hF1 σ hσ).2 _ _) (fun i j v => hsm σ hσ _ _ v) hb)]
      rfl
    · simp only [F, if_neg hO]
  rw [Finset.sum_congr rfl step1]
  apply comb_zero ch.support ch (fun σ k a => σ (e ▸ k.succAbove a)) F
  intro a ha
  apply hF2 e (fun τ => if F τ = a then 1 else 0)
  · intro g t
    simp only [hinvF]
  · intro t hb
    simp only [hvan t hb]
    rw [if_neg (Ne.symm ha)]

end ArtinGaloisProofs.StokesLabels
