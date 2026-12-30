import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.OneSimplex
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble ArtinGaloisProofs.CapProductCycle

def hspan {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {D : ℕ} (hD : X.q + X.q' = D) (hq : 0 < X.q)
    (L : X.Z → GL (Fin N) K) (P : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.Z) → X.δ → ℂ)
    (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (t : Fin D → X.Z) : ℂ :=
  if ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (t i)) then gW X hD hq L P F t else 0

theorem capOne_of (hPr : Prism) (hH : LabelHadamard) : CapOne := by
  unfold CapOne
  intro K _ _ N X o hm c ch L ϑ hS hc hcN hF hsm hL hϑ
  obtain ⟨P, hPe, hP0, hPd⟩ := hPr K N X L ϑ hS hL hϑ
  obtain ⟨hsupp, hcyc, -⟩ := hF
  have hpos : 0 < Fintype.card X.ι := by omega
  have htag : ∀ σ ∈ ch.support, ∀ i, (σ i).2 = X.tag σ := fun σ hσ i => by
    rw [Setup.tag, dif_pos hpos]
    exact (hsupp σ hσ).2 _ _
  have eL : ∀ F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ,
      evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = ∑ σ ∈ ch.support, (ch σ : ℂ) *
        F (List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by omega⟩)) (X.tag σ).out
          (X.straightSimplexDeRhamMap ϑ (X.tag σ).out fun i : Fin (X.q + 1) => ptγ X (L (σ ⟨i.val, by omega⟩))) := by
    intro F
    unfold capV labelSimplexChain
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul]), Finsupp.sum, vectorChainEval_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finsupp.sum_single_index (by simp), vectorChainEval_single, map_smul, smul_eq_mul]
    dsimp only
    have hl : List.drop X.q (List.ofFn fun i => L (σ i)) =
        List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by omega⟩) := by
      refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp only [List.length_drop, List.length_ofFn]
        omega
      · simp only [List.getElem_drop, List.getElem_ofFn]
    rw [hl]
    congr 2
    · unfold dRγ
      rw [dif_pos (by rw [List.length_take, List.length_ofFn]; omega)]
      congr 1
      funext i
      simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
  have eR : ∀ F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ,
      evV X F (chainLabels X L (X.cap hm ch (X.straightSimplexDeRhamMap ϑ))) = ∑ σ ∈ ch.support, (ch σ : ℂ) *
        F (List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by omega⟩)) (X.tag σ).out
          (X.straightSimplexDeRhamMap ϑ (X.tag σ).out fun i : Fin (X.q + 1) => (σ ⟨i.val, by omega⟩).1) := by
    intro F
    unfold chainLabels Setup.cap
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp), Finsupp.sum, vectorChainEval_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finsupp.sum_single_index (by simp), vectorChainEval_single, map_smul, smul_eq_mul]
    dsimp only
    have hl : (List.ofFn fun i : Fin (X.q' + 1) => L ((σ ⟨X.q + i.val, by omega⟩).1, (QuotientGroup.mk (X.tag σ).out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) =
        List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by omega⟩) := by
      refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp only [List.length_ofFn]
      · simp only [List.getElem_ofFn]
        congr 1
        refine Prod.ext rfl ?_
        simp [htag σ hσ]
    rw [hl]
  by_cases hq0 : X.q = 0
  · refine ⟨0, 0, by simp, fun F hF => ?_⟩
    rw [eL, eR, vectorChainBoundary_zero, vectorChainEval_zero, add_zero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hd := hPd (X.tag σ).out (fun i : Fin (X.q + 1) => σ ⟨i.val, by omega⟩) (fun i => (hsupp σ hσ).1 _)
    have h0 : ∑ k : Fin (X.q + 1), ((-1 : ℂ) ^ k.val) •
        P (X.tag σ).out (fun i => σ ⟨(k.succAbove i).val, by have := (k.succAbove i).isLt; omega⟩) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hP0 hq0, smul_zero]
    rw [h0, sub_eq_zero] at hd
    rw [hd]
  have hq : 0 < X.q := Nat.pos_of_ne_zero hq0
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  have hD : X.q + X.q' = Fintype.card X.ι - 1 := by omega
  refine ⟨∑ σ ∈ ch.support, Finsupp.single
      (List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by omega⟩), (X.tag σ).out)
      (((ch σ : ℂ) * (-1) ^ X.q) • P (X.tag σ).out fun i => σ ⟨i.val, by omega⟩),
    ∑ σ ∈ ch.support, ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      if ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (σ (e ▸ k.succAbove i))) then 0 else
        Finsupp.single (List.ofFn fun b : Fin (X.q' + 1) => L (σ (e ▸ k.succAbove ⟨X.q - 1 + b.val, by omega⟩)),
          (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2.out)
          (((ch σ : ℂ) * (-1) ^ k.val) • P (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2.out
            fun i => σ (e ▸ k.succAbove ⟨i.val, by omega⟩)), ?_, fun F hF => ?_⟩
  · intro x hx
    obtain ⟨σ, -, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    split_ifs at hx with hs
    · simp at hx
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx)
      refine not_spans_of_subset (fun γ hγ => ?_) hs
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hγ
      exact List.mem_ofFn.2 ⟨_, rfl⟩
  · have hz : ∀ t : Fin (Fintype.card X.ι - 1) → X.Z,
        ¬ ((∀ i, (t i).1 ∈ X.cone) ∧ (∀ i j, (t i).2 = (t j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X t) → gW X hD hq L P F t = 0 :=
      fun t h => by unfold gW; rw [if_neg h]
    have hinv : ∀ (g : GL (Fin N) K) t, hspan X hD hq L P F (fun a => X.vertexAction₂ g (t a)) = hspan X hD hq L P F t := by
      intro g t
      show hspan X hD hq L P F (ArtinGalois.SmallTriangulationOrientation.tr X g t) = hspan X hD hq L P F t
      unfold hspan
      rw [gW_tr_eq X hD hq hL hF hPe g t]
      by_cases hc' : ∀ i, (t i).1 ∈ X.cone
      · rw [ofFn_label_translate X hL g t hc', spans_map]
      · rw [hz t (fun h => hc' h.1)]
        simp
    have hbdc : ∀ t, X.Bdc c (Finset.univ.image t) → hspan X hD hq L P F t = 0 := by
      intro t ht
      unfold hspan
      by_cases h : (∀ i, (t i).1 ∈ X.cone) ∧ (∀ i j, (t i).2 = (t j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X t
      · rw [if_neg (hH K N X c L _ t hS hc hcN hL h.1 h.2.1 h.2.2 ht)]
      · rw [hz t h]
        simp
    have hf := int_to_complex (ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
      (fun p => ch p.1 * (-1) ^ p.2.val) (fun p a => p.1 (e ▸ p.2.succAbove a)) (hspan X hD hq L P F) fun φ hφ => by
        refine Eq.trans ?_ (hcyc e (fun t => φ (hspan X hD hq L P F t)) (fun g t => by rw [hinv]) fun t ht => by
          rw [hbdc t ht, hφ])
        rw [Finset.sum_product]
        simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_product] at hf
    push_cast at hf
    rw [eL, eR, vectorChainBoundary_sum, vectorChainEval_sum, vectorChainEval_sum, ← sub_eq_zero, ← hf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hcond : ∀ k : Fin (Fintype.card X.ι - 1 + 1), (∀ i, (σ (e ▸ k.succAbove i)).1 ∈ X.cone) ∧
        (∀ i j, (σ (e ▸ k.succAbove i)).2 = (σ (e ▸ k.succAbove j)).2) ∧
        ArtinGalois.SmallTriangulationOrientation.Small X (fun i => σ (e ▸ k.succAbove i)) :=
      fun k => ⟨fun i => (hsupp σ hσ).1 _, fun i j => (hsupp σ hσ).2 _ _, fun i j v => hsm σ hσ _ _ v⟩
    have h1 := capOne_sigma X hq hm L P F σ (hsupp σ hσ).1 (htag σ hσ) (hsm σ hσ) e hD _
      (hPd (X.tag σ).out (fun i : Fin (X.q + 1) => σ ⟨i.val, by omega⟩) fun i => (hsupp σ hσ).1 _)
    rw [map_sub] at h1
    have hb : ∀ k : Fin (Fintype.card X.ι - 1 + 1), evV X F (if ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (σ (e ▸ k.succAbove i)))
        then 0 else Finsupp.single (List.ofFn fun b : Fin (X.q' + 1) => L (σ (e ▸ k.succAbove ⟨X.q - 1 + b.val, by omega⟩)),
          (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2.out)
          (((ch σ : ℂ) * (-1) ^ k.val) • P (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2.out
            fun i => σ (e ▸ k.succAbove ⟨i.val, by omega⟩))) =
        ((ch σ : ℂ) * (-1) ^ k.val) * gW X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) -
        ((ch σ : ℂ) * (-1) ^ k.val) * hspan X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) := by
      intro k
      unfold hspan
      split_ifs with hs
      · rw [vectorChainEval_zero]
        ring
      · rw [vectorChainEval_single, map_smul, smul_eq_mul, mul_zero, sub_zero]
        dsimp only
        unfold gW
        rw [if_pos (hcond k)]
    rw [vectorChainEval_sum, Finset.sum_congr rfl fun k _ => hb k, Finset.sum_sub_distrib, vectorChainBoundary_single, vectorChainEval_sum, List.length_ofFn]
    simp only [vectorChainEval_single, map_smul, smul_eq_mul]
    have hbd : ∑ j ∈ Finset.range (X.q' + 2), (-1 : ℂ) ^ j * ((ch σ : ℂ) * (-1) ^ X.q *
        F ((List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by omega⟩)).eraseIdx j) (X.tag σ).out
          (P (X.tag σ).out fun i => σ ⟨i.val, by omega⟩)) =
        (ch σ : ℂ) * ((-1) ^ X.q * ∑ j ∈ Finset.range (X.q' + 2), (-1 : ℂ) ^ j *
          F ((List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by omega⟩)).eraseIdx j) (X.tag σ).out
            (P (X.tag σ).out fun i => σ ⟨i.val, by omega⟩)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hg : ∑ k : Fin (Fintype.card X.ι - 1 + 1), (ch σ : ℂ) * (-1) ^ k.val * gW X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) =
        (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * gW X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination (ch σ : ℂ) * h1 - hbd - hg

theorem labelledCapFine_of_labelChange_prism_hadamard (h1 : LabelledCapsHomologous) (h2 : Prism) (h3 : LabelHadamard) : ArtinGalois.FineFundamentalChainCap.LabelledCapFine := join h1 (capOne_of h2 h3)

end ArtinGaloisProofs.LabelHadamardSplit
