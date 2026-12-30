import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SeriesDivisibility.KernelStep
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinGaloisProofs.gap178k
namespace ArtinGaloisProofs.iter178b
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deltaE2 (hS : SplitS2 (p := p)) (hT : GammaSubOneOrderStep (p := p)) (hθ : Theta178 (p := p)) : TwistedGammaSubOneBound (p := p) := by
  intro z hz hp γ m hm he hne n B hBE hB
  obtain ⟨hQ, hQP, h3P⟩ := pow_pred_bounds_of_seven_le hp hm
  refine ⟨p ^ m + 4, fun c => ?_⟩
  have triv : c ≤ p ^ m + 4 → ∀ f : ℤ → Fl p, CongrModVarpiPow z c (completedCircleMulXPow z (p ^ m + 4) f) 0 := fun hc f =>
    congH_zero_iff_divW.2 (divW_of_le (divW_completedCircleMulXPow (p ^ m + 4) (divW_order_zero z f)) (by omega))
  by_cases hc : c < p ^ m + 4
  · refine ⟨fun F _ _ j => triv hc.le _, fun F _ => ⟨0, fun i => eSer_zero z, fun j => ?_⟩⟩
    rw [deltaB_zero]; exact triv hc.le _
  push_neg at hc
  have hmP : m < p ^ m := Nat.lt_pow_self (by omega)
  have hmc : m < c := by omega
  constructor
  · intro F hF hΔ j
    have hΔx : ∀ i, VarpiPowDvdCoeff z (c + 1) (DeltaB z c γ B (fun l => completedCircleMulXPow z 1 (F l)) i) := fun i => by
      rw [ArtinGaloisProofs.lift178.deltaB_completedCircleMulXPow]; exact divW_completedCircleMulXPow 1 (congH_zero_iff_divW.1 (hΔ i))
    choose FV FV' hFVs hFV's hFeq using fun i => (hS z hz hp).1 (F i) (hF i)
    have exp_decay_of_contraction : ∀ k, k + p ^ m + 3 ≤ c + 1 → ∀ i, VarpiPowDvdCoeff z k (FV i) ∧ VarpiPowDvdCoeff z k (FV' i) := by
      intro k
      induction k with
      | zero => intro _ i; exact ⟨divW_order_zero z _, divW_order_zero z _⟩
      | succ k ih =>
        intro hk i
        have ih' := ih (by omega)
        have dF : ∀ l, VarpiPowDvdCoeff z k (completedCircleMulXPow z 1 (F l)) := fun l => by
          rw [hFeq l]; exact divW_add (ih' l).1 (ih' l).2
        have d1 : VarpiPowDvdCoeff z (k + p ^ m + 3) (twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (F i)) - completedCircleMulXPow z 1 (F i)) := by
          have e : twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (F i)) - completedCircleMulXPow z 1 (F i) =
              DeltaB z c γ B (fun l => completedCircleMulXPow z 1 (F l)) i -
                ((∑ l, B l i • twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (F l))) - twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (F i))) := by
            unfold DeltaB; abel
          rw [e]
          exact divW_sub (divW_of_le (hΔx i) (by omega))
            (pert_bound B hB h3P k (fun l => divW_actH c γ (dF l)) i)
        rw [hFeq i] at d1
        exact kernel_step2 hS hT hθ hz hp hm hmc he hne k (hFVs i) (hFV's i) (ih' i).1 (ih' i).2 d1
    obtain ⟨d1, d2⟩ := exp_decay_of_contraction (c + 1 - (p ^ m + 3)) (by omega) j
    have dX : VarpiPowDvdCoeff z (c + 1 - (p ^ m + 3)) (completedCircleMulXPow z 1 (F j)) := by rw [hFeq j]; exact divW_add d1 d2
    have dF : VarpiPowDvdCoeff z (c - (p ^ m + 3)) (F j) :=
      divW_of_completedCircleMulXPow hz 1 (by rw [show c - (p ^ m + 3) + 1 = c + 1 - (p ^ m + 3) by omega]; exact dX)
    exact congH_zero_iff_divW.2 (divW_of_le (divW_completedCircleMulXPow (p ^ m + 4) dF) (by omega))
  · intro F hF
    have iter : ∀ t : ℕ, ∃ G : Fin n → ℤ → Fl p, (∀ i, IsFixedFieldSeries z (G i)) ∧
        ∀ j, VarpiPowDvdCoeff z (p ^ m + 2 + t) (completedCircleMulXPow z (p ^ m + 4) (F j) - DeltaB z c γ B G j) := by
      intro t
      induction t with
      | zero =>
        refine ⟨0, fun i => eSer_zero z, fun j => ?_⟩
        rw [deltaB_zero, sub_zero]
        exact divW_of_le (divW_completedCircleMulXPow _ (divW_order_zero z _)) (by omega)
      | succ t ih =>
        obtain ⟨G, hG, hd⟩ := ih
        have hH : ∀ j, IsFixedFieldSeries z (completedCircleMulXPow z (p ^ m + 4) (F j) - DeltaB z c γ B G j) := fun j =>
          eSer_sub (eSer_completedCircleMulXPow hz _ (hF j)) (eSer_deltaB_of_isZeta hz c γ hBE hG j)
        choose S hSs hSeq using fun j => divX hz (hH j) (divW_of_le (hd j) (by omega))
        choose V V' hVs hV's hVeq using fun j => (hS z hz hp).1 (S j) (hSs j)
        choose G' hG's dG' eG' using fun j => single_step2 hS hT hθ hz hp hm hmc he hne t (hVs j) (hV's j)
          (by rw [← hVeq j, hSeq j, show t + p ^ m + 2 = p ^ m + 2 + t by omega]; exact hd j)
        refine ⟨G + G', fun i => isFixedFieldSeries_add (hG i) (hG's i), fun j => ?_⟩
        have eG := eG' j
        rw [← hVeq j, hSeq j] at eG
        have e : completedCircleMulXPow z (p ^ m + 4) (F j) - DeltaB z c γ B (G + G') j =
            -((twistedTruncatedAction z c γ (G' j) - G' j - (completedCircleMulXPow z (p ^ m + 4) (F j) - DeltaB z c γ B G j)) +
              ((∑ l, B l j • twistedTruncatedAction z c γ (G' l)) - twistedTruncatedAction z c γ (G' j))) := by
          rw [deltaB_add]; unfold DeltaB; abel
        rw [e]
        exact divW_neg (divW_add (divW_of_le eG (by omega))
          (divW_of_le (pert_bound B hB h3P t (fun l => divW_actH c γ (dG' l)) j) (by omega)))
    obtain ⟨G, hG, hd⟩ := iter c
    exact ⟨G, hG, fun j k => divW_of_le (hd j) (by omega) k⟩

end
end ArtinGaloisProofs.iter178b
