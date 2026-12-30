import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.GaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.RankBoundField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.WeightZeroOrthogonality

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices Polynomial
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem map_eval_mulVec_eq_zero_of_mulVec_eq_zero {h a R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (π : Matrix (Fin a) (Fin R) (padicIntMvPowerSeries p h))
    (v : Fin R → padicIntMvPowerSeries p h) (hv : π *ᵥ v = 0) : π.map (ev p ζ) *ᵥ (fun r => ev p ζ (v r)) = 0 := by
  funext l
  have := congrArg (torsionEvalHom hζ) (congrFun hv l)
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, torsionEvalHom_apply, Pi.zero_apply, map_zero,
    Matrix.map_apply] using this

theorem rank_at_torsion_point_add_le (hPt : Pt_Cut p) (hGram : PointGramRankLeGenericRank p) {A : ChainFormData p} {act : OpenInertiaAction p A.h}
    {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)} {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]}
    {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)} {s : ℤ → ℕ} (hG : A.Gal act U N T s) (f : ℤ[X])
    (hf : ∀ k, k ≠ 0 → s k ≠ 0 → f.eval k = 0) {q t : ℕ} (m : Fin q → A.P) (w : Fin t → A.P)
    (π : Matrix (Fin A.h) (Fin A.R) (padicIntMvPowerSeries p A.h)) (hmJ : ∀ j, m j ∈ A.J) (hwm : ∀ i j, A.b (w i) (m j) = 0)
    (hm : ∀ j, π *ᵥ m j = 0) (hw : ∀ i, π *ᵥ w i = 0) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ)
    (h1 : LinearIndependent ℂ_[p] (Sum.elim (fun j r => ev p ζ (m j r)) (fun i r => ev p ζ (w i r))))
    (h2 : LinearIndependent ℂ_[p] (fun j r => ev p ζ⁻¹ (m j r))) (E : Matrix (Fin A.R) (Fin A.h) ℂ_[p]) :
    (π.map (ev p ζ) * (aeval (T.map (evA p ζ)) f * E)).rank + 2 * q + t ≤ 1 + A.R + A.kg := by
  classical
  have hA := hG.1
  set B := A.B.map (ev p ζ) with hB
  set F := aeval (T.map (evA p ζ)) f with hF
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 (SplittingAssembly.isUnit_det_B_map_ev A hA hζ)
  have hd := senOperatorPreservesCycles_holds p A act U N T s hG hPt ζ hζ
  obtain ⟨m', a, k, I, ha, hi, hsp, hcard, -⟩ := hG.2.2.2.2.2 ζ hζ
  have hbz : ∀ j v, ((fun r => ev p ζ⁻¹ (m j r)) ᵥ* B) ⬝ᵥ v = A.bz ζ v (fun r => ev p ζ⁻¹ (m j r)) := fun j v => by
    rw [ChainFormData.bz, Matrix.dotProduct_mulVec]
  have hcyc : ∀ z, A.dz ζ ⬝ᵥ z = 0 → ∀ j, ((fun r => ev p ζ⁻¹ (m j r)) ᵥ* B) ⬝ᵥ (F *ᵥ z) = 0 := fun z hz j => by
    rw [hbz]
    refine weightZeroCycleOrthogonality_holds p A act U N T s hG hPt ζ hζ m' a k ha hi hsp _ ?_ (fun i hk => ?_) _
      (Submodule.subset_span ⟨m j, hmJ j, rfl⟩)
    · rw [Matrix.dotProduct_mulVec, hF, vecMul_aeval_of_vecMul_eq_zero _ _ hd, smul_dotProduct, hz, smul_zero]
    · have hs : s (k i) ≠ 0 := fun h0 => by
        have hc := hcard (k i)
        have hpos : 0 < (Finset.univ.filter fun j => k j = k i).card := Finset.card_pos.2 ⟨i, by simp⟩
        have h10 : s 1 = s 0 := by simpa using hG.2.2.2.1 1
        have h0' := hG.2.2.2.2.1
        rw [hc, h0, if_neg hk] at hpos
        split_ifs at hpos with e1 e2
        · rw [e2] at h0; omega
        · omega
        · omega
      rw [hF, dotProduct_aeval_mulVec_eq_eval_mul _ _ _ (k i) hd (fun z hz => (hPt A act U N T hA hG.2.1).2.1 ζ hζ _ _ z (ha i) hz) f z hz,
        hf _ hk hs, Int.cast_zero, zero_mul]
  obtain ⟨u, hu0⟩ : ∃ u : Fin A.R → ℂ_[p], ∀ v, A.dz ζ ⬝ᵥ (v - (A.dz ζ ⬝ᵥ v) • u) = 0 := by
    by_cases h0 : A.dz ζ = 0
    · exact ⟨0, fun v => by simp [h0]⟩
    · obtain ⟨r, hr⟩ := Function.ne_iff.1 h0
      have hr : A.dz ζ r ≠ 0 := hr
      exact ⟨Pi.single r (A.dz ζ r)⁻¹, fun v => by
        rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_inv_cancel₀ hr, smul_eq_mul, mul_one, sub_self]⟩
  have := rank_mul_add_card_le_of_dotProduct_eq_zero (kg := A.kg) (π.map (ev p ζ)) (fun j r => ev p ζ (m j r)) (fun j => (fun r => ev p ζ⁻¹ (m j r)) ᵥ* B)
    (fun i r => ev p ζ (w i r)) h1
    (h2.map' B.vecMulLinear (LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff_isUnit.2 hu)))
    (fun j => map_eval_mulVec_eq_zero_of_mulVec_eq_zero hζ π _ (hm j)) (fun i => map_eval_mulVec_eq_zero_of_mulVec_eq_zero hζ π _ (hw i))
    (fun j i => by rw [hbz, ← ap_ev_b A hζ, hwm, ← torsionEvalHom_apply hζ, map_zero])
    (by simpa only [hbz, ← ap_ev_b A hζ] using hGram A hA q m hmJ ζ hζ) (F * E) (F *ᵥ u)
    (fun l => ⟨A.dz ζ ⬝ᵥ E.col l, fun j => by
      have e : (F * E).col l - (A.dz ζ ⬝ᵥ E.col l) • F *ᵥ u = F *ᵥ (E.col l - (A.dz ζ ⬝ᵥ E.col l) • u) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl
      rw [e]
      exact hcyc _ (hu0 _) j⟩)
  simpa only [Fintype.card_fin] using this

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
