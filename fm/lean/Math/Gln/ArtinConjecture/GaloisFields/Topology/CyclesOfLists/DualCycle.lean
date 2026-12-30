import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.StraightSimplexCochain
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.PoincareDualCycles ArtinSoluble ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ (K →+* ℂ)} {Φ : Finset E} {𝒱 : ArtinSoluble.L.Loc.Weight N} {k : E → ℤ}
  {eq : X.δ ≃ (E → 𝒱.d)}

theorem zOf_cycle (hM : Match X e Φ 𝒱 k X.U eq) (w : VCh X) (hw : IsListCycle X e 𝒱 k eq w) : X.Cycle true (zOf X w) := by
  refine ⟨?_, ?_⟩
  · intro c hc i
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hc)
    by_cases h : x.1.length = X.q + 1
    · rw [if_pos h] at hx
      have := Finsupp.support_single_subset hx
      rw [Finset.mem_singleton] at this
      subst this
      exact act_cone X _ _ (x0_cone X)
    · rw [if_neg h] at hx
      simp at hx
  · intro F hq hF
    have h0 := hw (thF X eq F) (isCx_thF_of_equivariant X hM F hq hF)
    unfold pr at h0
    unfold zOf
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [dotProduct_add, mul_add, Finset.sum_add_distrib])]
    refine Eq.trans ?_ h0
    apply Finsupp.sum_congr
    intro x _
    by_cases h : x.1.length = X.q + 1
    · rw [if_pos h, Finsupp.sum_single_index (by simp)]
      have hterm : ∀ i : Fin (X.q + 1), thF X eq F (x.1.eraseIdx i.val) x.2 =
          fun j => F x.2 ((fun m : Fin (X.q + 1) => X.act (x.1.getD m.val 1) (x0 X)) ∘ i.succAbove) (eq.symm j) := by
        intro i
        funext j
        have hl : (x.1.eraseIdx i.val).length = X.q := by
          have := i.isLt
          rw [List.length_eraseIdx, if_pos (by omega)]; omega
        simp only [thF, hl, if_true, Function.comp_def]
        congr 2
        funext m
        rw [getD_eraseIdx' x.1 X.q h i m 1]
      have hcob : cob (thF X eq F) x.1 = ∑ i : Fin (X.q + 1), ((-1 : ℤ) ^ i.val) • thF X eq F (x.1.eraseIdx i.val) := by
        rw [cob_eq_sum', h, Finset.sum_range]
      rw [hcob]
      simp only [Finset.sum_apply, Pi.smul_apply, hterm, Equiv.symm_apply_apply]
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        mul_assoc]
      rw [Finset.sum_comm]
    · rw [if_neg h, Finsupp.sum_zero_index]
      have hz : cob (thF X eq F) x.1 = 0 := by
        rw [cob_eq_sum']
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hl : (x.1.eraseIdx i).length ≠ X.q := by rw [List.length_eraseIdx, if_pos hi]; omega
        funext a j
        simp [thF, hl]
      simp [hz]

theorem labelCycleComparison_holds : LabelCycleComparison := by
  intro K _ _ N X E _ _ e Φ 𝒱 k eq L hM hS hL w hw
  refine ⟨zOf X w, zOf_cycle X hM w hw, fun θ hθ hc hd => ?_⟩
  rw [pairing_labels_eq_pullback X L hL eq θ hd w, pull_eq X L θ hc, cochainPairing_add_left, hw _ (isCx_Hc_of_isCx X L _ θ hθ), add_zero]

end ArtinGaloisProofs.ListUniversalCoefficients
