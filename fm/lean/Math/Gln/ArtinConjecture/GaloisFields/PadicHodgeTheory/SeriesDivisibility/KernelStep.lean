import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.LinearCombination
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CoordinateSplitting
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinGaloisProofs.gap178k
namespace ArtinGaloisProofs.iter178b
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem divX {z : Fl p} (hz : IsZeta z) {R : ℤ → Fl p} (hR : IsFixedFieldSeries z R) (h1 : VarpiPowDvdCoeff z 1 R) :
    ∃ S, IsFixedFieldSeries z S ∧ completedCircleMulXPow z 1 S = R := by
  have h : ∀ n, varpi z ∣ R n := fun n => by simpa using h1 n
  choose T hT using h
  refine ⟨fun m => T (m + 1), ⟨?_, ?_⟩, ?_⟩
  · intro k
    refine ((hR.1 (k + 1)).image (fun n => n - 1)).subset fun m hm => ?_
    simp only [Set.mem_setOf_eq, Set.mem_image] at hm ⊢
    refine ⟨m + 1, fun hc => hm ?_, by ring⟩
    rw [hT, pow_succ'] at hc
    exact (mul_dvd_mul_iff_left (varpi_ne hz)).1 hc
  · intro m hk hh
    have e1 := hR.2 (m + 1) hk hh
    rw [hT, map_mul, varpi_mem_fixedFieldIntegers hz hk hh] at e1
    exact mul_left_cancel₀ (varpi_ne hz) e1
  · funext n
    simp only [completedCircleMulXPow, pow_one]
    rw [show n - ((1 : ℕ) : ℤ) + 1 = n by push_cast; ring, ← hT]

section
variable (hS : SplitS2 (p := p)) (hT : GammaSubOneOrderStep (p := p)) (hθ : Theta178 (p := p))
include hS hT hθ

theorem single_step2 {z : Fl p} (hz : IsZeta z) (hp : 7 ≤ p) {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
    (he : EpsNear m γ) (hne : ¬ EpsNear (m + 1) γ) (k : ℕ) {hV hV' : ℤ → Fl p} (hVs : IsScaledCoefficientSeries z hV)
    (hV's : IsFractionalCoefficientSeries z hV') (hdiv : VarpiPowDvdCoeff z (k + p ^ m + 2) (hV + hV')) :
    ∃ G, IsFixedFieldSeries z G ∧ VarpiPowDvdCoeff z k G ∧ VarpiPowDvdCoeff z (k + p ^ m + 3) (twistedTruncatedAction z c γ G - G - (hV + hV')) := by
  obtain ⟨hsplit, hVas, hV'as, hVg, hV'g, hVx, hV'x, hVn, hV'n, hVd⟩ := hS z hz hp
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT z hz hp γ m hm he hne
  obtain ⟨hQ, hQP, h3P⟩ := pow_pred_bounds_of_seven_le hp hm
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

theorem kernel_step2 {z : Fl p} (hz : IsZeta z) (hp : 7 ≤ p) {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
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
end ArtinGaloisProofs.iter178b
