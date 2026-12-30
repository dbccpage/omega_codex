import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.BoundedCocycleLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.ChangeOfFrame
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.BoundedCoefficients

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

def isFrameCocycleAtEveryPrime {m : ℕ} (e : Fin m → Fin R → IteratedPowerSeries D.K) (c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)) : Prop :=
  ∀ σ, (fun i => D.star σ (e i)) = ivC e (c σ)

theorem isFrameCocycle_one_and_mul_atEveryPrime {n n' : ℕ} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
    {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))} (hF : D.Frame n n' ⊤ CE e g)
    {c : D.Γ → Matrix (Fin D.m) (Fin D.m) (PowerSeries D.K)} (hc : isFrameCocycleAtEveryPrime D e c) :
    c 1 = 1 ∧ ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ) := by
  refine ⟨ivC_injective_of_frame_atEveryPrime D hF ?_, fun σ τ => ivC_injective_of_frame_atEveryPrime D hF ?_⟩
  · rw [← hc 1, seriesCombination_one]; funext i; exact twistedAction_one_atEveryPrime D _
  · rw [← hc, ← seriesCombination_mul, ← hc, ← twistedAction_ivC_atEveryPrime, ← hc]; funext i; exact twistedAction_mul_atEveryPrime D _ _ _

theorem isFrameCocycle_base_change_atEveryPrime {m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K} {c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)}
    (hc : isFrameCocycleAtEveryPrime D e c) {G G' : Matrix (Fin m) (Fin m) (PowerSeries D.K)} (hG : G * G' = 1) :
    isFrameCocycleAtEveryPrime D (ivC e G) (fun σ => G' * c σ * ccS σ G) := by
  intro σ
  rw [twistedAction_ivC_atEveryPrime, hc σ, seriesCombination_mul, seriesCombination_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, Matrix.one_mul]

theorem exists_frame_bounded_cocycle_atEveryPrime (hL : TateAlgebraModuleAlmostOrthonormalBasisLattice) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n n' : ℕ) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))), D.Frame n n' ⊤ CE e g →
    (∀ w, D.IsHorizontalCycle n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n), w = ∑ i, (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i) →
    ∃ e1 g1 c, D.Frame n n' ⊤ CE e1 g1 ∧ isFrameCocycleAtEveryPrime D e1 c ∧ ∀ σ i k j, ‖coeff j (c σ i k)‖ * D.ρ n ^ j ≤ C0 := by
  obtain ⟨C0, hC0, hL⟩ := hL p D.m Fact.out
  refine ⟨C0, hC0, fun n n' CE e g hF hsp => ?_⟩
  obtain ⟨c0, -, hc0, hc1⟩ := D.toPBAtEveryPrime.ρ_val n
  have hρ := D.toPBAtEveryPrime.ρ_pos n
  obtain ⟨w, hw⟩ : ∃ w : (Fin D.m → TT D.K (D.ρ n)) → Fin R → IteratedPowerSeries D.K,
      ∀ f, w f = ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l := ⟨_, fun _ => rfl⟩
  have hwH : ∀ f, D.IsHorizontalCycle n ⊤ (w f) := fun f => hw f ▸ horizontal_sum_C_smul_atEveryPrime D (fun l => (hF.1 l).1) f
  obtain ⟨G, hG, hGb⟩ := hL D.K c0 (D.ρ n) (fun f => ‖fun r => D.gn n (w f r)‖) D.norm_p hc0 hc1
    (fun a f => by
      have e1 : w (a • f) = (C (a : PowerSeries D.K) : IteratedPowerSeries D.K) • w f := by
        simp [hw, Finset.smul_sum, smul_smul]
      have e2 : (fun r => D.gn n (w (a • f) r)) = g1 (D.ρ n) (a : PowerSeries D.K) • fun r => D.gn n (w f r) := by
        funext r
        rw [e1]; exact gn_C_mul₂_atEveryPrime D a ((hwH f).1 r)
      simp only [e2, norm_smul]
      rw [Real.norm_of_nonneg (gn_C_eq_g1_atEveryPrime D a ▸ (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1)])
    (fun f f' => by
      have e1 : w (f + f') = w f + w f' := by simp [hw, add_smul, Finset.sum_add_distrib]
      refine pi_norm_gn_le_atEveryPrime D _ (le_max_of_le_left (norm_nonneg _)) fun r => ?_
      rw [e1]
      exact (D.toPBAtEveryPrime.componentNorm_add_le_max ((hwH f).1 r) ((hwH f').1 r)).trans (max_le_max (gn_le_pi_norm_atEveryPrime D _ r) (gn_le_pi_norm_atEveryPrime D _ r)))
    (by simpa only [hw] using frame_coeff_g1_lower_bound_atEveryPrime D hF)
  have hGw : ∀ f, w (G *ᵥ f) = ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • ivC e (tateMatrixToSeries G) l := by
    intro f
    simp only [hw, ivC, tateMatrixToSeries, Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum,
      map_mul, Finset.sum_smul, Finset.smul_sum, smul_smul, Matrix.map_apply, Subring.subtype_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hF1 := frame_change_of_isUnit_det_atEveryPrime D hF G hG
  have key : ∀ σ i, ∃ f : Fin D.m → TT D.K (D.ρ n), D.star σ (ivC e (tateMatrixToSeries G) i) =
      ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • ivC e (tateMatrixToSeries G) l ∧
      ∀ l, g1 (D.ρ n) (f l : PowerSeries D.K) ≤ C0 := by
    intro σ i
    obtain ⟨f, hf⟩ := hsp _ (twistedAction_horizontal_atEveryPrime D σ (hF1.1 i).1)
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
    refine mul_le_of_le_one_right hC0.le (pi_norm_gn_le_atEveryPrime D _ zero_le_one fun r => ?_)
    exact (twistedAction_gn_le_atEveryPrime D σ (hF1.1 i).1.1 zero_le_one (fun r => (gn_le_pi_norm_atEveryPrime D _ r).trans h1) r).2
  choose f hf1 hf2 using key
  refine ⟨_, _, fun σ => Matrix.of fun l i => (f σ i l : PowerSeries D.K), hF1, fun σ => funext fun i => hf1 σ i,
    fun σ i k j => (g1_le hρ ((mem_tateAlgebra_iff_converges hρ _).mp (f σ k i).2) j).trans (hf2 σ k i)⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
