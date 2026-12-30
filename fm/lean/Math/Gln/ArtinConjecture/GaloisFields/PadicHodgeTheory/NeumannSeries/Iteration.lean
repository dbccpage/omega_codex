import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.SingleStep
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem divW_neg {z : Fl p} {k : ℕ} {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z k (-f) :=
  fun n => by simpa using (hf n).neg_right

theorem pert_bound {z : Fl p} {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) {P : ℕ}
    (hB : ∀ i j, piT z ^ P ∣ B i j - if i = j then 1 else 0) (h3 : 3 * (p - 1) ≤ P) (t : ℕ)
    {a : Fin n → ℤ → Fl p} (ha : ∀ i, VarpiPowDvdCoeff z t (a i)) (j : Fin n) :
    VarpiPowDvdCoeff z (t + P + 3) ((∑ i, B i j • a i) - a j) := by
  have e : (∑ i, B i j • a i) - a j = ∑ i, (B i j - if i = j then 1 else 0) • a i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [e]
  refine divW_sum _ _ fun i _ => fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := varpi_pow_dvd_of_piT_pow_dvd h3 (hB i j)
  rw [show t + P + 3 = (P + 3) + t by omega, pow_add]
  exact mul_dvd_mul h1 (ha i k)

theorem deltaB_add (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p))
    (G G' : Fin n → ℤ → Fl p) (j : Fin n) :
    DeltaB z c γ B (G + G') j = DeltaB z c γ B G j + DeltaB z c γ B G' j := by
  unfold DeltaB
  simp only [Pi.add_apply, actH_add, smul_add, Finset.sum_add_distrib]
  abel

theorem deltaB_zero (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) (j : Fin n) :
    DeltaB z c γ B 0 j = 0 := by
  unfold DeltaB
  simp [actH_zero]

theorem eSer_deltaB_of_isZeta {z : Fl p} (hz : IsZeta z) (c : ℕ) (γ : Γ p) {n : ℕ} {B : Matrix (Fin n) (Fin n) (Fl p)}
    (hBE : ∀ i j, B i j ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) {G : Fin n → ℤ → Fl p} (hG : ∀ i, IsFixedFieldSeries z (G i)) (j : Fin n) :
    IsFixedFieldSeries z (DeltaB z c γ B G j) :=
  eSer_sub (eSer_finset_sum _ _ fun i _ => eSer_smul₂ (hBE i j) (eSer_actH_of_isZeta hz c γ (hG i))) (hG j)

theorem deltaE (hS : SplitS (p := p)) (hT : GammaSubOneOrderStep (p := p)) (hθ : Theta178 (p := p)) : TwistedGammaSubOneBound (p := p) := by
  intro z hz hp γ m hm he hne n B hBE hB
  obtain ⟨hQ, hQP, h3P⟩ := pow_pred_bounds_of_seven_le hp hm
  refine ⟨p ^ m + 3, fun c => ?_⟩
  have triv : c ≤ p ^ m + 3 → ∀ f : ℤ → Fl p, CongrModVarpiPow z c (completedCircleMulXPow z (p ^ m + 3) f) 0 := fun hc f =>
    congH_zero_iff_divW.2 (divW_of_le (divW_completedCircleMulXPow (p ^ m + 3) (divW_order_zero z f)) (by omega))
  by_cases hc : c < p ^ m + 3
  · refine ⟨fun F _ _ j => triv hc.le _, fun F _ => ⟨0, fun i => eSer_zero z, fun j => ?_⟩⟩
    rw [deltaB_zero]; exact triv hc.le _
  push_neg at hc
  have hmP : m < p ^ m := Nat.lt_pow_self (by omega)
  have hmc : m < c := by omega
  constructor
  · intro F hF hΔ j
    choose FV FV' hFVs hFV's hFeq using fun i => (hS z hz hp).1 (F i) (hF i)
    have exp_decay_of_contraction : ∀ k, k + p ^ m + 3 ≤ c → ∀ i, VarpiPowDvdCoeff z k (FV i) ∧ VarpiPowDvdCoeff z k (FV' i) := by
      intro k
      induction k with
      | zero => intro _ i; exact ⟨divW_order_zero z _, divW_order_zero z _⟩
      | succ k ih =>
        intro hk i
        have ih' := ih (by omega)
        have dF : ∀ l, VarpiPowDvdCoeff z k (F l) := fun l => by rw [hFeq l]; exact divW_add (ih' l).1 (ih' l).2
        have d1 : VarpiPowDvdCoeff z (k + p ^ m + 3) (twistedTruncatedAction z c γ (F i) - F i) := by
          have e : twistedTruncatedAction z c γ (F i) - F i =
              DeltaB z c γ B F i - ((∑ l, B l i • twistedTruncatedAction z c γ (F l)) - twistedTruncatedAction z c γ (F i)) := by
            unfold DeltaB; abel
          rw [e]
          exact divW_sub (divW_of_le (congH_zero_iff_divW.1 (hΔ i)) (by omega))
            (pert_bound B hB h3P k (fun l => divW_actH c γ (dF l)) i)
        rw [hFeq i] at d1
        exact kernel_step hS hT hθ hz hp hm hmc he hne k (hFVs i) (hFV's i) (ih' i).1 (ih' i).2 d1
    obtain ⟨d1, d2⟩ := exp_decay_of_contraction (c - (p ^ m + 3)) (by omega) j
    have dF : VarpiPowDvdCoeff z (c - (p ^ m + 3)) (F j) := by rw [hFeq j]; exact divW_add d1 d2
    exact congH_zero_iff_divW.2 (divW_of_le (divW_completedCircleMulXPow (p ^ m + 3) dF) (by omega))
  · intro F hF
    have iter : ∀ t : ℕ, ∃ G : Fin n → ℤ → Fl p, (∀ i, IsFixedFieldSeries z (G i)) ∧
        ∀ j, VarpiPowDvdCoeff z (p ^ m + 2 + t) (completedCircleMulXPow z (p ^ m + 3) (F j) - DeltaB z c γ B G j) := by
      intro t
      induction t with
      | zero =>
        refine ⟨0, fun i => eSer_zero z, fun j => ?_⟩
        rw [deltaB_zero, sub_zero]
        exact divW_of_le (divW_completedCircleMulXPow _ (divW_order_zero z _)) (by omega)
      | succ t ih =>
        obtain ⟨G, hG, hd⟩ := ih
        have hH : ∀ j, IsFixedFieldSeries z (completedCircleMulXPow z (p ^ m + 3) (F j) - DeltaB z c γ B G j) := fun j =>
          eSer_sub (eSer_completedCircleMulXPow hz _ (hF j)) (eSer_deltaB_of_isZeta hz c γ hBE hG j)
        choose G' hG's dG' eG' using fun j => single_step hS hT hθ hz hp hm hmc he hne t (hH j)
          (by rw [show t + p ^ m + 2 = p ^ m + 2 + t by omega]; exact hd j)
        refine ⟨G + G', fun i => isFixedFieldSeries_add (hG i) (hG's i), fun j => ?_⟩
        have e : completedCircleMulXPow z (p ^ m + 3) (F j) - DeltaB z c γ B (G + G') j =
            -((twistedTruncatedAction z c γ (G' j) - G' j - (completedCircleMulXPow z (p ^ m + 3) (F j) - DeltaB z c γ B G j)) +
              ((∑ l, B l j • twistedTruncatedAction z c γ (G' l)) - twistedTruncatedAction z c γ (G' j))) := by
          rw [deltaB_add]; unfold DeltaB; abel
        rw [e]
        exact divW_neg (divW_add (divW_of_le (eG' j) (by omega))
          (divW_of_le (pert_bound B hB h3P t (fun l => divW_actH c γ (dG' l)) j) (by omega)))
    obtain ⟨G, hG, hd⟩ := iter c
    exact ⟨G, hG, fun j k => divW_of_le (hd j) (by omega) k⟩

end
end ArtinGaloisProofs.gap178k
