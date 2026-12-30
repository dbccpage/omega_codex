import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.FrameChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.HorizontalCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ChangeOfLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.DivisionByVariable

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {n : ℕ} {CE : ℝ}

theorem frame_change_of_isUnit_det₂_atEveryPrime {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}
    (hF : D.Frame n ⊤ CE e g) (G : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) (hG : IsUnit G.det) :
    D.Frame n ⊤ CE (ivC e (tateMatrixToSeries G)) (Gᵀ * g * G.map (tateAlgebraNegVariable _ _)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hr : ∀ i, (fun q => restrictYZero (wg D.cu (ivC e (tateMatrixToSeries G) i) q)) =
      ∑ l, constantCoeff (tateMatrixToSeries G l i) • fun q => restrictYZero (wg D.cu (e l) q) := fun i => by
    rw [wedge_ivC]; exact restrictYZero_seriesCombination (fun l => wg D.cu (e l)) (tateMatrixToSeries G) i
  refine ⟨fun i => ⟨hor_sum_C_smul_atEveryPrime D (fun l => (h1 l).1) (fun l => G l i), ?_⟩, ?_, ?_, fun i k => ?_, ?_⟩
  · rw [hr]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h1 l).2
  · rw [show (fun i => fun q => restrictYZero (wg D.cu (ivC e (tateMatrixToSeries G) i) q)) = _ from funext hr]
    rw [Fintype.linearIndependent_iff] at h2 ⊢
    intro a ha
    have hd : ((tateMatrixToSeries G).map constantCoeff).det ≠ 0 := by
      have := (hG.map ((constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype)).ne_zero
      rwa [RingHom.map_det] at this
    have h0 : (tateMatrixToSeries G).map constantCoeff *ᵥ a = 0 := by
      funext l
      refine h2 _ ?_ l
      rw [← ha]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (a _)]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd h0)
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    refine (hG.mul h3).mul ?_
    have := hG.map (tateAlgebraNegVariable D.K (D.ρ n))
    rwa [RingHom.map_det] at this
  · have e1 : ∀ f : TT D.K (D.ρ n), ((tateAlgebraNegVariable D.K (D.ρ n) f : TT D.K (D.ρ n)) : PowerSeries D.K) =
        rescale (-1 : D.K) (f : PowerSeries D.K) := fun _ => rfl
    simp only [ivC, b_left, b_right, h4, io2_C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, e1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      tateMatrixToSeries, Subring.subtype_apply]
    first
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · intro q0
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ := h5 q0
    have e1 : ivC (ivC e (tateMatrixToSeries G)) (tateMatrixToSeries G⁻¹) = e := by
      rw [seriesCombination_mul, tateMatrixToSeries, tateMatrixToSeries, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hG,
        Matrix.map_one _ (map_zero _) (map_one _), seriesCombination_one]
    have e2 : ∑ k, (∑ l, μ l * C ((G⁻¹ k l : TT D.K (D.ρ n)) : PowerSeries D.K)) • ivC e (tateMatrixToSeries G) k =
        ∑ l, μ l • e l := by
      conv_rhs => rw [← e1]
      generalize ivC e (tateMatrixToSeries G) = e'
      simp only [ivC, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; rfl
    refine ⟨_, fun k => A_top_sum₂_atEveryPrime D Finset.univ fun l => A_top_mul₂_atEveryPrime D (hμ1 l) (A_top_C₂_atEveryPrime D (G⁻¹ k l)), fun i => ?_, ?_⟩
    · rw [e2, wedge_ivC]
      simp only [ivC, b_left, fun i => (hμ2 i).symm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [e2]; exact hμ3

theorem exists_frame_lower_level_atEveryPrime {j : ℕ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
    {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ (n + j)))} (hF : D.Frame (n + j) ⊤ CE e g) :
    ∃ g', D.Frame n ⊤ (CE * (p : ℝ) ^ j) e g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hn : n ≤ n + j := Nat.le_add_right _ _
  have hρ : D.ρ n ≤ D.ρ (n + j) := by
    unfold PBAtEveryPrime.ρ
    exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) hn
  obtain ⟨g', hg1, hg2⟩ := exists_isUnit_det_of_subring_le (invariantFrame_TT_le (D.toPBAtEveryPrime.ρ_pos n) hρ) g h3
  refine ⟨g', fun i => ⟨⟨fun r => (D.toPBAtEveryPrime.A_mono hn ((h1 i).1.1 r)).1, (h1 i).1.2.1, (h1 i).1.2.2.1,
    fun q => (D.toPBAtEveryPrime.A_mono hn ((h1 i).1.2.2.2 q)).1⟩, (h1 i).2⟩, h2, hg1,
    fun i k => ?_, ?_⟩
  · rw [hg2, h4]
  · intro q0
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ := h5 q0
    refine ⟨μ, fun k => (D.toPBAtEveryPrime.A_mono hn (hμ1 k)).1, hμ2, fun r => ?_⟩
    have hA : D.A (n + j) ⊤ (wg D.cu (∑ k, μ k • e k) r) := A_top_wedge_atEveryPrime D (fun r => by
      rw [Finset.sum_apply]; exact A_top_sum₂_atEveryPrime D _ fun k => A_top_mul₂_atEveryPrime D (hμ1 k) ((h1 k).1.1 r)) r
    refine (D.toPBAtEveryPrime.A_mono hn hA).2.2.trans ((hμ3 r).trans (le_of_eq ?_))
    ring

theorem frame_subfield_of_star_invariant_atEveryPrime {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}
    (hF : D.Frame n ⊤ CE e g) (hs : ∀ σ i, wg D.cu (D.star σ (e i) - e i) = 0) : D.Frame n D.F CE e g := by
  obtain ⟨h1, h2⟩ := hF
  refine ⟨fun i => ⟨⟨(h1 i).1.1, (h1 i).1.2.1, (h1 i).1.2.2.1,
    fun q => D.toPBAtEveryPrime.levelRing_of_fixed_by_delta ((h1 i).1.2.2.2 q) fun σ hσ => ?_⟩, (h1 i).2⟩, h2⟩
  rw [← wedge_twistedAction_of_mem_De_atEveryPrime D hσ, wedge_sub_eq_zero_iff.mp (hs σ i)]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
