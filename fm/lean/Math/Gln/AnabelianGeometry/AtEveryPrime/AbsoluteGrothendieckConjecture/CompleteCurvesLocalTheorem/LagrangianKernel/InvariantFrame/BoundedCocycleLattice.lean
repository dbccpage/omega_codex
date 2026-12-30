import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.BoundedCocycleLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.FrameChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.CoefficientBounds

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

def frameCocycleRelationAtEveryPrime {m : ℕ} (e : Fin m → Fin R → IteratedPowerSeries D.K) (c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)) : Prop :=
  ∀ σ, (fun i => wg D.cu (D.star σ (e i))) = ivC (fun i => wg D.cu (e i)) (c σ)

theorem wedge_star_frameChange_atEveryPrime {m : ℕ} (σ : D.Γ) (e : Fin m → Fin R → IteratedPowerSeries D.K) (G : Matrix (Fin m) (Fin m) (PowerSeries D.K)) :
    (fun i => wg D.cu (D.star σ (ivC e G i))) = ivC (fun i => wg D.cu (D.star σ (e i))) (ccS σ G) :=
  funext fun i => by rw [congrFun (twistedAction_frameChange_atEveryPrime D σ e G) i, wedge_ivC]

theorem cocycle_of_frameCocycleRelation_atEveryPrime {n : ℕ} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
    {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))} (hF : D.Frame n ⊤ CE e g)
    {c : D.Γ → Matrix (Fin D.m) (Fin D.m) (PowerSeries D.K)} (hc : frameCocycleRelationAtEveryPrime D e c) :
    c 1 = 1 ∧ ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ) := by
  refine ⟨frame_coefficients_injective_atEveryPrime D hF ?_, fun σ τ => frame_coefficients_injective_atEveryPrime D hF ?_⟩
  · rw [← hc 1, seriesCombination_one]; funext i; rw [twistedAction_one₂_atEveryPrime]
  · rw [← hc, ← seriesCombination_mul, ← hc, ← wedge_star_frameChange_atEveryPrime]
    funext i
    rw [twistedAction_mul₂_atEveryPrime]
    exact wedge_twistedAction_congr_atEveryPrime D σ (by rw [wedge_ivC]; exact congrFun (hc τ) i)

theorem frameCocycleRelation_frameChange_atEveryPrime {m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K} {c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)}
    (hc : frameCocycleRelationAtEveryPrime D e c) {G G' : Matrix (Fin m) (Fin m) (PowerSeries D.K)} (hG : G * G' = 1) :
    frameCocycleRelationAtEveryPrime D (ivC e G) (fun σ => G' * c σ * ccS σ G) := by
  intro σ
  rw [wedge_star_frameChange_atEveryPrime, hc σ, show (fun i => wg D.cu (ivC e G i)) = _ from funext (wedge_ivC D.cu e G), seriesCombination_mul, seriesCombination_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, Matrix.one_mul]

theorem exists_frame_bounded_cocycle₂_atEveryPrime (hL : TateAlgebraModuleAlmostOrthonormalBasisLattice) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : ℕ) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))), D.Frame n ⊤ CE e g →
    (∀ w, D.IsHorizontalCycle₂ n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n),
      wg D.cu (w - ∑ i, (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i) = 0) →
    ∃ e1 g1 c, D.Frame n ⊤ CE e1 g1 ∧ frameCocycleRelationAtEveryPrime D e1 c ∧ ∀ σ i k j, ‖coeff j (c σ i k)‖ * D.ρ n ^ j ≤ C0 := by
  obtain ⟨C0, hC0, hL⟩ := hL p D.m Fact.out
  refine ⟨C0, hC0, fun n CE e g hF hsp => ?_⟩
  obtain ⟨c0, -, hc0, hc1⟩ := D.toPBAtEveryPrime.ρ_val n
  have hρ := D.toPBAtEveryPrime.ρ_pos n
  obtain ⟨w, hw⟩ : ∃ w : (Fin D.m → TT D.K (D.ρ n)) → Fin R → IteratedPowerSeries D.K,
      ∀ f, w f = ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l := ⟨_, fun _ => rfl⟩
  have hwH : ∀ f, D.IsHorizontalCycle₂ n ⊤ (w f) := fun f => hw f ▸ hor_sum_C_smul_atEveryPrime D (fun l => (hF.1 l).1) f
  obtain ⟨G, hG, hGb⟩ := hL D.K c0 (D.ρ n) (fun f => ‖fun r => D.gn n (wg D.cu (w f) r)‖) D.norm_p hc0 hc1
    (fun a f => by
      have e1 : w (a • f) = (C (a : PowerSeries D.K) : IteratedPowerSeries D.K) • w f := by
        simp [hw, Finset.smul_sum, smul_smul]
      have e2 : (fun r => D.gn n (wg D.cu (w (a • f)) r)) =
          g1 (D.ρ n) (a : PowerSeries D.K) • fun r => D.gn n (wg D.cu (w f) r) := by
        funext r
        rw [e1, wedge_smul_right]; exact gn_C_mul₃_atEveryPrime D a ((hwH f).2.2.2 r)
      simp only [e2, norm_smul]
      rw [Real.norm_of_nonneg (gn_C_eq_g1₂_atEveryPrime D a ▸ (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1)])
    (fun f f' => by
      have e1 : w (f + f') = w f + w f' := by simp [hw, add_smul, Finset.sum_add_distrib]
      refine pi_norm_gn_le₂_atEveryPrime D _ (le_max_of_le_left (norm_nonneg _)) fun r => ?_
      rw [e1, wedge_add_right]
      exact (D.toPBAtEveryPrime.componentNorm_add_le_max ((hwH f).2.2.2 r) ((hwH f').2.2.2 r)).trans
        (max_le_max (gn_le_pi_norm₂_atEveryPrime D _ r) (gn_le_pi_norm₂_atEveryPrime D _ r)))
    (by simpa only [hw] using frame_coefficient_le_norm_wedge_atEveryPrime D hF)
  have hGw : ∀ f, w (G *ᵥ f) = ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • ivC e (tateMatrixToSeries G) l := by
    intro f
    simp only [hw, ivC, tateMatrixToSeries, Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum,
      map_mul, Finset.sum_smul, Finset.smul_sum, smul_smul, Matrix.map_apply, Subring.subtype_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hF1 := frame_change_of_isUnit_det₂_atEveryPrime D hF G hG
  have key : ∀ σ i, ∃ f : Fin D.m → TT D.K (D.ρ n), wg D.cu (D.star σ (ivC e (tateMatrixToSeries G) i)) =
      wg D.cu (∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • ivC e (tateMatrixToSeries G) l) ∧
      ∀ l, g1 (D.ρ n) (f l : PowerSeries D.K) ≤ C0 := by
    intro σ i
    obtain ⟨f, hf⟩ := hsp _ (hor_star_atEveryPrime D σ (hF1.1 i).1)
    rw [wedge_sub_eq_zero_iff] at hf
    have e1 : G *ᵥ (G⁻¹ *ᵥ f) = f := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
    refine ⟨G⁻¹ *ᵥ f, by rw [← hGw, e1, hw, hf], fun l => ((hGb _).2 l).trans ?_⟩
    have h1 := (hGb (Pi.single i 1)).1 1 zero_le_one (fun l => by
      refine ciSup_le fun j => ?_
      by_cases hl : l = i
      · subst hl
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · simp [coeff_one, hj.ne']
      · simp [hl])
    have e2 : w (G *ᵥ Pi.single i 1) = ivC e (tateMatrixToSeries G) i := by
      rw [hGw, Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]; simp
    simp only [e2] at h1
    simp only [e1, hw, ← hf]
    refine mul_le_of_le_one_right hC0.le (pi_norm_gn_le₂_atEveryPrime D _ zero_le_one fun r => ?_)
    exact (gn_wedge_star_le_atEveryPrime D σ (hF1.1 i).1.2.2.2 zero_le_one (fun r => (gn_le_pi_norm₂_atEveryPrime D _ r).trans h1) r)
  choose f hf1 hf2 using key
  refine ⟨_, _, fun σ => Matrix.of fun l i => (f σ i l : PowerSeries D.K), hF1,
    fun σ => funext fun i => (hf1 σ i).trans (wedge_ivC D.cu _ (Matrix.of fun l i => (f σ i l : PowerSeries D.K)) i),
    fun σ i k j => (g1_le hρ ((mem_tateAlgebra_iff_converges hρ _).mp (f σ k i).2) j).trans (hf2 σ k i)⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
