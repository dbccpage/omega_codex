import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.HyperplaneSupport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.ConjugatePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ApproximantHyperplanes

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_class_proportional_to_vis_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) (hz : z.Level) (XX : Finset z.G.CC)
    (hX : z.Reps XX) (w : Fin (M.d + 1) → z.G.CC) (hw : z.IsVisible₂ w) (k0 : Fin (M.d + 1)) (h0 : w k0 ≠ 0) :
    ∃ x ∈ XX, z.E x k0 k0 ≠ 0 ∧ ∀ k, ∃ la, ∀ j, z.E x j k = la * w j := by
  classical
  obtain ⟨-, XX', hX', hne⟩ := hw
  obtain ⟨x', hx', hat⟩ : ∃ x' ∈ XX', z.HasBlockPointAt x' w := by
    by_contra hc
    push Not at hc
    refine hne (funext fun i => funext fun k => Finset.sum_eq_zero fun x hx => ?_)
    exact absurd (Finset.mem_filter.1 hx).2 (hc x (Finset.mem_filter.1 hx).1)
  obtain ⟨x, hx, he⟩ := hX.2.2 x' (hX'.1 x' hx')
  have e1 := (((hI.cl X _ z).2.2.2.2.2.2.1 _).2.2.2.1 _ he).2
  have e2 : z.E x = z.E x' := by
    funext j k
    simp only [PtAtEveryPrime.E, e1]
  refine ⟨x, hx, ?_, by rw [e2]; exact hat.2⟩
  rw [e2]
  obtain ⟨r, y, hr, hy⟩ := (hI.r1 X M z hM hz x' (hX'.1 x' hx')).1
  have hE : ∀ j k, z.E x' j k = r * z.G.frm (z.c j) y * z.G.frm (z.c k) y := fun j k => by
    simp only [PtAtEveryPrime.E, hy]
    exact Cl.cl_frm_smul _ _ _ _ _
  obtain ⟨k, hk⟩ : ∃ k, z.G.frm (z.c k) y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hat.1 (funext fun i => funext fun k => by rw [hy, hc, mul_zero]; rfl)
  obtain ⟨la, hla⟩ := hat.2 k
  have h1 : la ≠ 0 := fun h => mul_ne_zero (mul_ne_zero hr hk) hk (by rw [← hE, hla, h, zero_mul])
  have h2 : z.G.frm (z.c k0) y ≠ 0 := fun h => mul_ne_zero h1 h0 (by rw [← hla, hE, h, mul_zero, zero_mul])
  rw [hE]
  exact mul_ne_zero (mul_ne_zero hr h2) h2

theorem mem_limitPoints_of_supp_of_hyperplane₃_atEveryPrime (hG : G0AtEveryPrime X) (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l δ : ℕ)
    (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) (h : IsLimitChowForm₃AtEveryPrime Φ l δ Ch Cht)
    (hnz : polynomialInSecondVariables p Ch (baseLevelHyperplane₃AtEveryPrime Φ l) ≠ 0) (y : Φ.J l → Φ.C 0) (h1 : y (Φ.ι0 l a) = 1) (hS : Supp p Ch y)
    (hH : ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) : y ∈ Φ.LimitsOfVisiblePoints a l := by
  classical
  obtain ⟨hF, -, hL⟩ := hI.lim (hyperfilter ℕ) (Φ.C l) _ δ Cht Ch (Φ.z l).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C l)).1) h.1 h.2.2.1
  have hφ1 : Φ.φ0 l (y (Φ.ι0 l a)) ≠ 0 := by rw [h1, map_one]; exact one_ne_zero
  obtain ⟨yt, hyt, hev⟩ := (hL _ _ (tendsto_scaled_theta_baseLevelHyperplane₂_atEveryPrime hNL Φ l) (chAt_phi0_baseLevelHyperplane_ne_zero₂_atEveryPrime hNL Φ l Ch hnz)).2.2 (fun j => Φ.φ0 l (y j))
    (fun h0 => hφ1 (congrFun h0 _))
    (by rw [← sum_baseLevelHyperplane_mul₃_atEveryPrime] at hH; simpa only [map_sum, map_mul, map_zero] using congrArg (Φ.φ0 l) hH)
    ((((hI.pts (Φ.C l) _ δ Ch hF).2.2.2 (Φ.C 0) (baseLevelFieldEmbeddingAtEveryPrime hNL Φ l)).2.1 y).1 hS)
  have hytj : ∀ j, Tendsto (fun t => yt t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (y j))) := fun j => tendsto_pi_nhds.1 hyt j
  have hp : ∀ t j, (p : Φ.C l) ^ Φ.e t l j ≠ 0 := fun t j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hna := (hytj _).eventually_ne hφ1
  obtain ⟨x, hx⟩ : ∃ x : Φ.I l, ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisible₂ (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) ∧
      ∀ b j, Φ.Y l x t j b = Φ.Y l x t (Φ.ι0 l a) b / yt t (Φ.ι0 l a) * yt t j := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [hev, hna, h.2.2.2, Φ.reps l] with t a1 a2 a3 a4
    obtain ⟨y0, b1, b2⟩ := ((a3 (Φ.C l)).2 _ a1.1).1 a1.2.2
    simp only [map_pow, map_natCast] at b2
    have b3 : (Φ.zt t l).IsVisible₂ fun j => (p : Φ.C l) ^ Φ.e t l j * yt t j :=
      (vis_dim_one_and_vis_of_spec_hyperplane_atEveryPrime hI hG Φ l t y0 b1).2 _ (fun h0 => mul_ne_zero (hp t _) a2 (congrFun h0 _)) b2 (by
        rw [← a1.2.1]
        exact Finset.sum_congr rfl fun j _ => by ring)
    have b4 : (p : Φ.C l) ^ Φ.e t l (Φ.ι0 l a) * yt t (Φ.ι0 l a) ≠ 0 := mul_ne_zero (hp t _) a2
    obtain ⟨u, hu, c1, c2⟩ := exists_class_proportional_to_vis_atEveryPrime hI _ (Φ.full l) (Φ.lev t l) _ a4.2 _ b3 (Φ.ι0 l a) b4
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨x, ?_, fun b j => ?_⟩
    · obtain ⟨la, hla⟩ := c2 (Φ.ι0 l a)
      have h2 : la ≠ 0 := fun h0 => c1 (by rw [hla, h0]; exact zero_mul _)
      have h3 := vis_const_mul₂_atEveryPrime _ la h2 _ b3
      simp only [← hla] at h3
      exact h3
    · obtain ⟨la, hla⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j b =
          la * ((p : Φ.C l) ^ Φ.e t l j * yt t j) := by
        obtain ⟨la, hla⟩ := c2 (Φ.ι0 l b)
        exact ⟨la, fun j => (Vt.approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x t j b).symm.trans (hla j)⟩
      have h2 : ∀ j, Φ.Y l x t j b = la * yt t j := fun j => by
        apply mul_left_cancel₀ (hp t j)
        rw [hla]
        ring
      rw [h2, h2, mul_div_cancel_right₀ _ a2]
  refine ⟨h1, x, hx.mono fun t ht => ht.1, fun b j j' => ?_⟩
  have h2 := ((((hB0 X A Φ).1 l x).1 a b).div (hytj _) hφ1).mul
    (((hytj j).mul_const (Φ.φ0 l (y j'))).sub ((hytj j').mul_const (Φ.φ0 l (y j))))
  rw [mul_comm (Φ.φ0 l (y j)), sub_self, mul_zero] at h2
  refine h2.congr' (hx.mono fun t ht => ?_)
  beta_reduce
  rw [ht.2 b j, ht.2 b j', Pi.div_apply]
  ring

end

end AbsoluteGrothendieck.LevelTower.Yy
