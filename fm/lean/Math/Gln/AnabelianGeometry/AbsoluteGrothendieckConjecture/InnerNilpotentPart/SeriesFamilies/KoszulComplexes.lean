import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.DivisionLiftsMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.AugmentationBound

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem rootsOfUnity_of_forall_isLevelTorsionPoint {h k : ℕ} (Q : (Fin h → ℂ_[p]) → Prop) (H : ∀ z, isLevelTorsionPoint p k z → Q fun m => 1 + z m)
    (ζ : Fin h → ℂ_[p]) (hζ : ∀ m, ζ m ^ (p ^ k) = 1) : Q ζ := by
  have := H (fun m => ζ m - 1) (fun m => by simpa using hζ m)
  simpa using this

theorem isLevelTorsionPoint_zero (h k : ℕ) : isLevelTorsionPoint p k (0 : Fin h → ℂ_[p]) := fun m => by simp

theorem groupRingEvalAtRoots_one_add_zero {h k : ℕ} (c : (Fin h → ZMod (p ^ k)) → ℂ_[p]) :
    groupRingEvalAtRoots p c (fun m => 1 + (0 : Fin h → ℂ_[p]) m) = ∑ a, c a := by simp [groupRingEvalAtRoots]

def hasStandardGridForm {h : ℕ} (rh : Fin h → tateSeriesFamily p h) (s : Fin h → ℂ_[p]) (q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k))
    (π : Equiv.Perm (Fin h)) : Prop :=
  (∀ i, s i ≠ 0) ∧ ∀ k z (hz : isLevelTorsionPoint p k z) i, seriesFamilyEval hz (rh i) = contractionCoeffAtRoots p s (q k) π i fun m => 1 + z m

variable {h : ℕ} {rh : Fin h → tateSeriesFamily p h} {s : Fin h → ℂ_[p]} {q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k)}
  {π : Equiv.Perm (Fin h)}

theorem seriesFamilyEval_zero_of_hasStandardGridForm (hr : hasStandardGridForm rh s q π) (k : ℕ) (i : Fin h) : seriesFamilyEval (isLevelTorsionPoint_zero h k) (rh i) = 0 := by
  rw [hr.2]; simp [contractionCoeffAtRoots]

theorem exists_eval_ne_zero_of_torsionPoint_ne_zero (hr : hasStandardGridForm rh s q π) {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (h0 : z ≠ 0) :
    ∃ i, seriesFamilyEval hz (rh i) ≠ 0 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h0
  refine ⟨π.symm m, ?_⟩
  rw [hr.2]
  unfold contractionCoeffAtRoots
  refine mul_ne_zero (mul_ne_zero (hr.1 _) (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ fun e => ?_)) ?_
  · have := hz l
    rw [show 1 + z l = 0 from e, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne'] at this
    exact zero_ne_one this
  · simpa using hm

theorem exists_groupRing_family_eval_eq_mul (hD : PowerSeriesDivisionStep p) (hH : ProportionalGridVectorIsMultiple p) (hr : hasStandardGridForm rh s q π) (hh : 0 < h) {n : ℕ} {b : Fin h → tateSeriesFamily p h}
    (hb : ∀ i, seriesFamilyHasOrder n (b i))
    (hv : ∀ k z (hz : isLevelTorsionPoint p k z), ∃ β : ℂ_[p], ∀ i, seriesFamilyEval hz (b i) = β * seriesFamilyEval hz (rh i)) :
    ∃ β : levelCoeffFamily p h, coeffFamilyHasOrder n β ∧ ∀ k z (hz : isLevelTorsionPoint p k z) i,
      seriesFamilyEval hz (b i) = (groupRingEvalAtRoots p (β k) fun m => 1 + z m) * seriesFamilyEval hz (rh i) := by
  choose c hc he using fun i => exists_coeffFamily_eq_seriesFamilyJet hD 0 0 (n := n) (hb i) (fun _ _ _ m _ hm => absurd hm (Nat.not_lt_zero m))
  have he' : ∀ i k z (hz : isLevelTorsionPoint p k z), seriesFamilyEval hz (b i) = groupRingEvalAtRoots p (c i k) fun m => 1 + z m := he
  obtain ⟨B, hB, hc⟩ := coeffFamilyOrder_uniform_bound hc
  obtain ⟨C, hC, hH⟩ := hH h s π hr.1 hh
  have key := fun k => hH k (q k) (fun i => c i k) _ (fun i => hc i k) (fun i => by
      obtain ⟨β, hβ⟩ := hv k 0 (isLevelTorsionPoint_zero h k)
      rw [← groupRingEvalAtRoots_one_add_zero, ← he' i k 0 (isLevelTorsionPoint_zero h k), hβ, seriesFamilyEval_zero_of_hasStandardGridForm hr, mul_zero])
    (rootsOfUnity_of_forall_isLevelTorsionPoint _ fun z hz i j => by
      obtain ⟨β, hβ⟩ := hv k z hz
      rw [← he' _ k z hz, ← he' _ k z hz, ← hr.2 k z hz, ← hr.2 k z hz, hβ, hβ]; ring)
  choose β hβ hv using key
  refine ⟨β, ⟨C * B, mul_nonneg hC hB, fun k a => by rw [mul_assoc]; exact hβ k a⟩, fun k z hz i => ?_⟩
  rw [he', hr.2, hv k _ hz]

theorem exists_sub_augmentation_eq_sum_seriesFamilyEval (hL : LiftExists p) (hA : AugmentationIdealGenerators p) (hr : hasStandardGridForm rh s q π) {n : ℕ} {μ : levelCoeffFamily p h} (hμ : coeffFamilyHasOrder n μ) :
    ∃ γ : Fin h → tateSeriesFamily p h, (∀ i, seriesFamilyHasOrder n (γ i)) ∧ ∀ k z (hz : isLevelTorsionPoint p k z),
      (groupRingEvalAtRoots p (μ k) fun m => 1 + z m) - ∑ a, μ k a = ∑ i, seriesFamilyEval hz (γ i) * seriesFamilyEval hz (rh i) := by
  obtain ⟨B, hB, hμ⟩ := hμ
  obtain ⟨C, hC, hA⟩ := hA h s π hr.1
  choose γ hγ hv using fun k => hA k (q k) (μ k) _ (hμ k)
  choose F hF hE using fun i => exists_seriesFamily_lift_coeffFamily hL (n := n) (c := fun k => γ k i)
    ⟨C * B, mul_nonneg hC hB, fun k a => by rw [mul_assoc]; exact hγ k i a⟩
  refine ⟨F, hF, fun k z hz => ?_⟩
  rw [hv k _ hz]
  exact Finset.sum_congr rfl fun i _ => by rw [hE, hr.2]

theorem tendsto_augmentation_koszul_zero (hr : hasStandardGridForm rh s q π) {n : ℕ} {c : Finset (Fin h) → levelCoeffFamily p h} (hc : ∀ J, coeffFamilyHasOrder n (c J))
    (hv : ∀ J' : Finset (Fin h), J'.card = n → ∀ k z (hz : isLevelTorsionPoint p k z),
      ∑ j ∈ J'ᶜ, insertionSign J' j * seriesFamilyEval hz (rh j) * (groupRingEvalAtRoots p (c (insert j J') k) fun m => 1 + z m) = 0)
    (J : Finset (Fin h)) (hJ : J.card = n + 1) :
    Filter.Tendsto (fun k => ∑ a, c J k a) Filter.atTop (nhds 0) := by
  obtain ⟨B, hB, hc⟩ := coeffFamilyOrder_uniform_bound hc
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ k, ‖∑ a, c J k a‖ ≤ B * ((p : ℝ)⁻¹) ^ k := fun k => by
    refine (augmentationBoundAtTorsionPoints_holds h k (n + 1) (fun J => c J k) _ s (q k) π (fun J' i => insertionSign J' i) hr.1
      (fun J' i _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (fun J => hc J k)
      (fun J' hJ' => rootsOfUnity_of_forall_isLevelTorsionPoint _ fun z hz => ?_) J hJ).trans (le_of_eq ?_)
    · rw [← Finset.compl_eq_univ_sdiff, ← hv J' (by omega) k z hz]
      exact Finset.sum_congr rfl fun i _ => by rw [hr.2]
    · have : (p : ℝ) ≠ 0 := by positivity
      simp only [add_mul, pow_add, inv_pow, one_mul]; field_simp
  refine squeeze_zero_norm key ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).const_mul B

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
