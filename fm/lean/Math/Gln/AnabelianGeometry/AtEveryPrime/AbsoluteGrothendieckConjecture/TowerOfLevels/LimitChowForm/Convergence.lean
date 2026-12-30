import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Convergence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.PointsOverBase.SaturatedClassSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Hyperplanes

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_limit_point_of_visible_class_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l δ : ℕ)
    (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) (h : IsLimitChowForm₂AtEveryPrime Φ l δ Ch Cht)
    (hnz : polynomialInSecondVariables p Ch (levelZeroHyperplane₂AtEveryPrime Φ l) ≠ 0) (x : Φ.I l) (hv : Φ.IsEventuallyVisible₄ l x a) (hg : Φ.EtaCoordsLevelZero (Φ.ancestorZero l x) a a ≠ 0) :
    ∃ y : Φ.J l → Φ.C 0, y (Φ.ι0 l a) = 1 ∧ Φ.PointTendsTo₆ l x y ∧ Supp p Ch y ∧
      ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 := by
  obtain ⟨hF, -, hL⟩ := hI.lim (hyperfilter ℕ) (Φ.C l) _ δ Cht Ch (Φ.z l).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C l)).1) h.1 h.2.2.1
  obtain ⟨b1, ⟨C, b2⟩, -, -, b5, -⟩ := (hB0 X A Φ).1 l x
  have hne := PointsOverBase.tt_ne_atEveryPrime Φ hg
  obtain ⟨la, w, hw0, hw, hwH, hwS⟩ := (hL _ _ (tendsto_scaled_theta_levelZeroHyperplane₂_atEveryPrime hNL Φ l) (chAt_map_levelZeroHyperplane_ne_zero_atEveryPrime hNL Φ l Ch hnz)).2.1
    (fun t j => Φ.Y l x t j a) (by
      filter_upwards [hne, hv, b5, h.2.2.2] with t a1 a2 a3 a4
      have h0 : (fun j => Φ.Y l x t j a) ≠ 0 := fun h0 => a1 (congrFun h0 _)
      refine ⟨h0, ?_, ((a4 (Φ.C l)).2 _ h0).2 ⟨_, a2, ?_⟩⟩
      · have h1 := ((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.2.2 _ a3).2.1 (Φ.ι0 l a)
        simp only [VisiblePointTransport.E_rep_eq_pow_mul_Y₃_atEveryPrime] at h1
        have h2 : ∑ j, (Φ.z l).G.θ j * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a) = 0 := h1
        rw [← h2]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp only [VisiblePointTransport.E_rep_eq_pow_mul_Y₃_atEveryPrime, map_pow, map_natCast]
        exact fun _ _ _ hf => hf)
  have hwj : ∀ j, Tendsto (fun t => la t * Φ.Y l x t j a) NonprincipalUltrafilter (𝓝 (w j)) := fun j => tendsto_pi_nhds.1 hw j
  have hE : Φ.φ0 l (Φ.EtaCoordsLevelZero (Φ.ancestorZero l x) a a) ≠ 0 := (map_ne_zero _).2 hg
  have hla : Tendsto la NonprincipalUltrafilter (𝓝 (w (Φ.ι0 l a) / Φ.φ0 l (Φ.EtaCoordsLevelZero (Φ.ancestorZero l x) a a))) :=
    ((hwj _).div (b1 a a) hE).congr' (hne.mono fun t ht => mul_div_cancel_right₀ _ ht)
  have hc : w (Φ.ι0 l a) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hla
    refine hw0 (funext fun j => tendsto_nhds_unique (hwj j) ?_)
    exact hla.zero_mul_isBoundedUnder_le ⟨C, b2.mono fun t ht => ht j a⟩
  obtain ⟨-, hS, hpt⟩ := (hI.pts (Φ.C l) _ δ Ch hF).2.2.2 (Φ.C 0) (levelZeroEmbeddingAtEveryPrime hNL Φ l)
  obtain ⟨μ, y0, hy0⟩ := hpt (levelZeroHyperplane₂AtEveryPrime Φ l) w hnz hwH hwS
  have hy1 : ∀ j, w j = μ * Φ.φ0 l (y0 j) := fun j => congrFun hy0 j
  have hμ : μ ≠ 0 := fun h0 => hc (by rw [hy1, h0, zero_mul])
  have hya : y0 (Φ.ι0 l a) ≠ 0 := fun h0 => hc (by rw [hy1, h0, map_zero, mul_zero])
  have hya' : Φ.φ0 l (y0 (Φ.ι0 l a)) ≠ 0 := (map_ne_zero _).2 hya
  have hφ : ∀ j, Φ.φ0 l (y0 j / y0 (Φ.ι0 l a)) = (w (Φ.ι0 l a))⁻¹ * w j := fun j => by
    rw [map_div₀, hy1, hy1]
    field_simp
  have h1 : (fun j => y0 j / y0 (Φ.ι0 l a)) (Φ.ι0 l a) = 1 := div_self hya
  refine ⟨fun j => y0 j / y0 (Φ.ι0 l a), h1, (PointsOverBase.tt_at_atEveryPrime Φ hI hg h1).2 fun j => ?_, (hS _).2 ?_, ?_⟩
  · rw [hφ, mul_comm, ← div_eq_mul_inv]
    refine ((hwj j).div (hwj _) hc).congr' ?_
    filter_upwards [(hwj _).eventually_ne hc] with t ht
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul ht)
  · have h2 := supp_const_mul Ch _ (inv_ne_zero hc) w hwS
    simp only [← hφ] at h2
    exact h2
  · rw [← sum_levelZeroHyperplane_mul₂_atEveryPrime Φ l fun j => y0 j / y0 (Φ.ι0 l a)]
    apply (Φ.φ0 l).injective
    simp only [map_sum, map_mul, hφ, map_zero]
    rw [← mul_zero (w (Φ.ι0 l a))⁻¹, ← hwH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end

end AbsoluteGrothendieck.W77.LimitChowForm
