import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.LevelCardinality

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem eval_pi_single_one {h R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (i : Fin R) :
    (fun r => ev p ζ ((Pi.single i 1 : Fin R → padicIntMvPowerSeries p h) r)) = Pi.single i 1 := by
  funext r
  rw [← torsionEvalHom_apply hζ]
  by_cases e : r = i
  · subst e; simp
  · simp [e]
theorem eval_formMatrix_mulVec_relation_eq_boundary_inv (A : ChainFormData p) (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.B.map (ev p ζ) *ᵥ A.ρz ζ = A.dz ζ⁻¹ := by
  funext i
  have h1 := congrArg (ev p ζ) (hA.2.2.1 (Pi.single i 1))
  rw [ap_ev_b A hζ, ap_ev_inv hζ, ap_ev_d A (ap_tor_inv hζ), eval_pi_single_one (ap_tor_inv hζ)] at h1
  simp only [ChainFormData.bz, single_one_dotProduct, dotProduct_single_one] at h1
  exact h1
theorem rho_B (A : ChainFormData p) (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (y : Fin A.R → ℂ_[p]) :
    (A.B.map (ev p ζ) *ᵥ y) ⬝ᵥ A.ρz ζ⁻¹ = -(A.dz ζ ⬝ᵥ y) := by
  have h0 : A.ρz ζ⁻¹ ᵥ* A.B.map (ev p ζ) = -A.dz ζ := by
    funext i
    have h1 := congrArg (torsionEvalHom hζ) (hA.2.2.2.1 (Pi.single i 1))
    rw [map_neg, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_b A hζ, ap_ev_d A hζ, eval_pi_single_one hζ, ChainFormData.bz,
      Matrix.dotProduct_mulVec] at h1
    simp only [dotProduct_single_one] at h1
    exact h1
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, h0, neg_dotProduct]
theorem exists_eq_smul_of_dotProduct_eq_zero_imp {K : Type} [Field K] {R : ℕ} (ρ v : Fin R → K) (h : ∀ x, x ⬝ᵥ ρ = 0 → x ⬝ᵥ v = 0) :
    ∃ c : K, v = c • ρ := by
  by_cases h0 : ρ = 0
  · exact ⟨0, funext fun r => by simpa using h (Pi.single r 1) (by simp [h0])⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 h0
    have hs : ρ s ≠ 0 := hs
    refine ⟨v s / ρ s, funext fun r => ?_⟩
    have := h (ρ s • Pi.single r 1 - ρ r • Pi.single s 1) (by simp [sub_dotProduct, smul_dotProduct, mul_comm])
    simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this

variable (p)
theorem weightZeroCycleOrthogonality_holds : WeightZeroCycleOrthogonality p := by
  classical
  intro A act U N T s hG hPt ζ hζ m a k ha _ hsp y hy hay w hw
  have hA := hG.1
  obtain ⟨m', a', k', I, ha', hi', hsp', -, hann, hI1, -⟩ := hG.2.2.2.2.2 ζ⁻¹ (ap_tor_inv hζ)
  set B := A.B.map (ev p ζ) with hB
  have hu : IsUnit B.det := SplittingAssembly.isUnit_det_B_map_ev A hA hζ
  have hBB : ∀ x, B *ᵥ (B⁻¹ *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hBB' : ∀ x, B⁻¹ *ᵥ (B *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hP : ∀ i j, k i + k' j ≠ 1 → a i ⬝ᵥ (B⁻¹ *ᵥ a' j) = 0 := fun i j hk =>
    (hPt A act U N T hA hG.2.1).1 ζ hζ (k i) (k' j) (a i) (a' j) _ (ha i) (ha' j) hk (hBB _)
  obtain ⟨c, e, hc⟩ := hsp' (B *ᵥ y) (by rw [hB, rho_B A hA hζ, hy, neg_zero])
  have hρ : B⁻¹ *ᵥ A.dz ζ⁻¹ = A.ρz ζ := by rw [← eval_formMatrix_mulVec_relation_eq_boundary_inv A hA hζ, hBB']
  have hyy : ∀ i, a i ⬝ᵥ y = ∑ j, c j * (a i ⬝ᵥ (B⁻¹ *ᵥ a' j)) := fun i => by
    rw [← hBB' y, hc, Matrix.mulVec_add, Matrix.mulVec_smul, hρ, dotProduct_add, dotProduct_smul, (ha i).1,
      smul_zero, add_zero, Matrix.mulVec_sum, dotProduct_sum]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hc0 : ∀ j0, k' j0 ≠ 1 → c j0 = 0 := fun j0 hj0 => by
    let c' : Fin m' → ℂ_[p] := fun j => if k' j = k' j0 then c j else 0
    have hav : ∀ i, a i ⬝ᵥ (B⁻¹ *ᵥ ∑ j, c' j • a' j) = 0 := fun i => by
      rw [Matrix.mulVec_sum, dotProduct_sum]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      by_cases hk : k i + k' j0 = 1
      · rw [← hay i (by omega), hyy i]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases e1 : k' j = k' j0
        · simp only [c', if_pos e1]
        · rw [hP i j (by omega), mul_zero, mul_zero]
      · refine Finset.sum_eq_zero fun j _ => ?_
        by_cases e1 : k' j = k' j0
        · rw [hP i j (by omega), mul_zero]
        · simp only [c', if_neg e1, zero_mul]
    have hdv : A.dz ζ ⬝ᵥ (B⁻¹ *ᵥ ∑ j, c' j • a' j) = 0 := by
      rw [← neg_eq_zero, ← rho_B A hA hζ, hBB, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, (ha' j).1, smul_zero]
    obtain ⟨e', he'⟩ := exists_eq_smul_of_dotProduct_eq_zero_imp (A.ρz ζ) (B⁻¹ *ᵥ ∑ j, c' j • a' j) fun x hx => by
      obtain ⟨c2, e2, rfl⟩ := hsp x hx
      rw [add_dotProduct, smul_dotProduct, hdv, smul_zero, add_zero, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, hav, smul_zero]
    have h3 := congrArg (B *ᵥ ·) he'
    simp only [hBB, Matrix.mulVec_smul] at h3
    rw [hB, eval_formMatrix_mulVec_relation_eq_boundary_inv A hA hζ] at h3
    simpa [c'] using congrFun (hi' c' e' h3) j0
  rw [ChainFormData.bz, dotProduct_comm]
  exact (hann (B *ᵥ y)).2 ⟨c, e, fun j hj => hc0 j fun e1 => hj (hI1 j e1), hc⟩ w hw

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
