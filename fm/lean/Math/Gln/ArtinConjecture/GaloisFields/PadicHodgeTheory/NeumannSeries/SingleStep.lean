import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.ThetaExpansion
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem completedCircleAction_inv {z : Fl p} (hz : IsZeta z) (γ : Γ p) (f : ℤ → Fl p) : completedCircleAction z γ (completedCircleAction z γ⁻¹ f) = f := by
  funext n
  have e := ArtinGaloisProofs.CircleCohomologyDescent.ratio_zpow hz γ γ⁻¹ n
  rw [mul_inv_cancel, ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (kerEps (p := p)).one_mem), one_zpow,
    Units.val_one] at e
  simp only [completedCircleAction, map_mul]
  rw [← σF_mul, mul_inv_cancel, σF_one, mul_assoc, ← e, mul_one]

theorem actH_mem_of_closed {z : Fl p} (c : ℕ) (γ : Γ p) (Sr : (ℤ → Fl p) → Prop)
    (hadd : ∀ f g, Sr f → Sr g → Sr (f + g) ∧ Sr (f - g)) (hg : ∀ f, Sr f → Sr (completedCircleAction z γ f))
    (hx : ∀ (k : ℕ) f, Sr f → Sr (completedCircleMulXPow z k f)) (hn : ∀ (j : ℕ) f, Sr f → Sr ((j : Fl p) • f))
    {f : ℤ → Fl p} (hf : Sr f) : Sr (twistedTruncatedAction z c γ f) := by
  have h0 : Sr 0 := by simpa using (hadd f f hf hf).2
  unfold twistedTruncatedAction
  generalize Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c + 1) = s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hadd _ _ (hn _ _ (hx _ _ (hg _ hf))) ih).1

theorem pow_pred_bounds_of_seven_le (hp : 7 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    7 ≤ p ^ (m - 1) ∧ 7 * p ^ (m - 1) ≤ p ^ m ∧ 3 * (p - 1) ≤ p ^ m := by
  have e : p ^ m = p * p ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : p ≤ p ^ (m - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, by rw [e]; exact Nat.mul_le_mul_right _ hp, ?_⟩
  have h2 : 3 * (p - 1) ≤ 3 * p := by omega
  have h3 : 3 * p ≤ p * p ^ (m - 1) := by nlinarith
  rw [e]; omega

section
variable (hS : SplitS (p := p)) (hT : GammaSubOneOrderStep (p := p)) (hθ : Theta178 (p := p))
include hS hT hθ

theorem single_step {z : Fl p} (hz : IsZeta z) (hp : 7 ≤ p) {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
    (he : EpsNear m γ) (hne : ¬ EpsNear (m + 1) γ) (k : ℕ) {h : ℤ → Fl p} (hh : IsFixedFieldSeries z h)
    (hdiv : VarpiPowDvdCoeff z (k + p ^ m + 2) h) :
    ∃ G, IsFixedFieldSeries z G ∧ VarpiPowDvdCoeff z k G ∧ VarpiPowDvdCoeff z (k + p ^ m + 3) (twistedTruncatedAction z c γ G - G - h) := by
  obtain ⟨hsplit, hVas, hV'as, hVg, hV'g, hVx, hV'x, hVn, hV'n, hVd⟩ := hS z hz hp
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT z hz hp γ m hm he hne
  obtain ⟨hQ, hQP, h3P⟩ := pow_pred_bounds_of_seven_le hp hm
  obtain ⟨hV, hV', hVs, hV's, rfl⟩ := hsplit h hh
  obtain ⟨dV, dV'⟩ := hT4 hV hV' (k + p ^ m) hVs hV's (by simpa [add_assoc] using hdiv)
  obtain ⟨A, hAs, hA⟩ := hVd (p ^ m) hV hVs (divW_of_le dV (by omega))
  have dA : VarpiPowDvdCoeff z k A := divW_of_completedCircleMulXPow hz (p ^ m) (by rw [hA]; exact dV)
  obtain ⟨j₀, hj₀⟩ := theta_unit hθ hm hmc he hne
  set C : Fl p := ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : Fl p) with hC
  set GV : ℤ → Fl p := (j₀ : Fl p) • completedCircleAction z γ⁻¹ A with hGV
  have hGVs : IsScaledCoefficientSeries z GV := hVn _ _ (hVg _ _ hAs)
  have dGV : VarpiPowDvdCoeff z k GV := divW_smul _ (divW_completedCircleAction _ dA)
  have hVeq : C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ GV) = hV := by
    rw [hGV, completedCircleAction_natCast_smul, completedCircleAction_inv hz, completedCircleMulXPow_smul, smul_smul, mul_comm, hj₀, one_smul, hA]
  obtain ⟨G', hG's, hG'⟩ := hT2 hV' hV's
  have hk1 : (k + p ^ m - (2 * p ^ (m - 1) + 2)) + 2 * p ^ (m - 1) + 2 = k + p ^ m := by omega
  obtain ⟨dG', eG'⟩ := hG' (k + p ^ m - (2 * p ^ (m - 1) + 2)) (by rw [hk1]; exact dV')
  refine ⟨GV + G', isFixedFieldSeries_add hGVs.1 hG's.1, divW_add dGV (divW_of_le dG' (by omega)), ?_⟩
  have key : twistedTruncatedAction z c γ (GV + G') - (GV + G') - (hV + hV') =
      (completedCircleAction z γ GV - GV) + (twistedTruncatedAction z c γ GV - completedCircleAction z γ GV - C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ GV)) +
      (completedCircleAction z γ G' - G' - hV') + C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ G') +
      (twistedTruncatedAction z c γ G' - completedCircleAction z γ G' - C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ G')) := by
    rw [actH_add, ← hVeq]; abel
  rw [key]
  refine divW_add (divW_add (divW_add (divW_add ?_ ?_) ?_) ?_) ?_
  · exact hT1 GV k hGVs dGV
  · exact divW_of_le (theta_expand hθ hm hmc he hne dGV) (by omega)
  · exact divW_of_le eG' (by omega)
  · exact divW_smul _ (divW_of_le (divW_completedCircleMulXPow _ (divW_completedCircleAction γ dG')) (by omega))
  · exact divW_of_le (theta_expand hθ hm hmc he hne dG') (by omega)

theorem kernel_step {z : Fl p} (hz : IsZeta z) (hp : 7 ≤ p) {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
    (he : EpsNear m γ) (hne : ¬ EpsNear (m + 1) γ) (k : ℕ) {FV FV' : ℤ → Fl p} (hVs : IsScaledCoefficientSeries z FV)
    (hV's : IsFractionalCoefficientSeries z FV') (dV : VarpiPowDvdCoeff z k FV) (dV' : VarpiPowDvdCoeff z k FV')
    (hdiv : VarpiPowDvdCoeff z (k + p ^ m + 3) (twistedTruncatedAction z c γ (FV + FV') - (FV + FV'))) :
    VarpiPowDvdCoeff z (k + 1) FV ∧ VarpiPowDvdCoeff z (k + 1) FV' := by
  obtain ⟨hsplit, hVas, hV'as, hVg, hV'g, hVx, hV'x, hVn, hV'n, hVd⟩ := hS z hz hp
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT z hz hp γ m hm he hne
  obtain ⟨hQ, hQP, h3P⟩ := pow_pred_bounds_of_seven_le hp hm
  obtain ⟨j₀, hj₀⟩ := theta_unit hθ hm hmc he hne
  set C : Fl p := ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : Fl p) with hC
  have sV : IsScaledCoefficientSeries z (twistedTruncatedAction z c γ FV - FV) :=
    (hVas _ _ (actH_mem_of_closed c γ (IsScaledCoefficientSeries z) hVas (hVg γ) hVx hVn hVs) hVs).2
  have sV' : IsFractionalCoefficientSeries z (twistedTruncatedAction z c γ FV' - FV') :=
    (hV'as _ _ (actH_mem_of_closed c γ (IsFractionalCoefficientSeries z) hV'as (hV'g γ) hV'x hV'n hV's) hV's).2
  have hsum : (twistedTruncatedAction z c γ FV - FV) + (twistedTruncatedAction z c γ FV' - FV') = twistedTruncatedAction z c γ (FV + FV') - (FV + FV') := by
    rw [actH_add]; abel
  obtain ⟨dS, dS'⟩ := hT4 _ _ (k + p ^ m + 1) sV sV' (by rw [hsum]; simpa [add_assoc] using hdiv)
  constructor
  · have e : C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ FV) = (twistedTruncatedAction z c γ FV - FV) - (completedCircleAction z γ FV - FV) -
        (twistedTruncatedAction z c γ FV - completedCircleAction z γ FV - C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ FV)) := by abel
    have d : VarpiPowDvdCoeff z (k + 1 + p ^ m) (C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ FV)) := by
      rw [e]
      refine divW_sub (divW_sub (divW_of_le dS (by omega)) (divW_of_le (hT1 FV k hVs dV) (by omega)))
        (divW_of_le (theta_expand hθ hm hmc he hne dV) (by omega))
    exact divW_of_completedCircleAction γ (divW_of_completedCircleMulXPow hz (p ^ m) (divW_of_smul hj₀ d))
  · have e : completedCircleAction z γ FV' - FV' = (twistedTruncatedAction z c γ FV' - FV') - C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ FV') -
        (twistedTruncatedAction z c γ FV' - completedCircleAction z γ FV' - C • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ FV')) := by abel
    have hk2 : (k + p ^ m - (2 * p ^ (m - 1) + 2)) + 2 * p ^ (m - 1) + 2 = k + p ^ m := by omega
    have d : VarpiPowDvdCoeff z ((k + p ^ m - (2 * p ^ (m - 1) + 2)) + 2 * p ^ (m - 1) + 2) (completedCircleAction z γ FV' - FV') := by
      rw [hk2, e]
      refine divW_sub (divW_sub (divW_of_le dS' (by omega)) (divW_smul _ (divW_completedCircleMulXPow _ (divW_completedCircleAction γ dV'))))
        (divW_of_le (theta_expand hθ hm hmc he hne dV') (by omega))
    exact divW_of_le (hT3 FV' _ hV's d) (by omega)

end

end
end ArtinGaloisProofs.gap178k
