import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ApproximantHyperplanes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.NormalisedPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.NoBasePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.Existence

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def baseFieldAlgHom₂AtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) : Φ.C 0 →ₐ[ℂ_[p]] Φ.C l :=
  { Φ.φ0 l with commutes' := (hNL X A Φ.toApAtEveryPrime.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }

theorem form_at_embedded_baseHyperplane_ne_zero_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (h : polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0) :
    polynomialInSecondVariables p Ch (fun j => Φ.φ0 l (baseHyperplane₂AtEveryPrime Φ l j)) ≠ 0 := by
  have h1 := chAt_map_semilinear (RingHom.id _) (Φ.φ0 l) (baseFieldAlgHom₂AtEveryPrime hNL Φ l).commutes Ch (baseHyperplane₂AtEveryPrime Φ l)
  rw [MvPolynomial.map_id] at h1
  rw [h1]
  exact fun h0 => h (MvPolynomial.map_injective _ (Φ.φ0 l).injective (by rw [h0, map_zero]))

theorem tendsto_scaled_hyperplane_baseHyperplane₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) :
    Tendsto (fun t j => (p : Φ.C l) ^ Φ.e t l j * (Φ.z l).G.θ j) NonprincipalUltrafilter (𝓝 fun j => Φ.φ0 l (baseHyperplane₂AtEveryPrime Φ l j)) := by
  obtain ⟨hinj, -, -, hθ⟩ := (hNL X A Φ.toApAtEveryPrime.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine tendsto_pi_nhds.2 fun j => ?_
  by_cases hj : j ∈ Set.range (Φ.ι0 l)
  · obtain ⟨b, rfl⟩ := hj
    have h1 : baseHyperplane₂AtEveryPrime Φ l (Φ.ι0 l b) = (Φ.z 0).G.θ b := by
      simp [baseHyperplane₂AtEveryPrime, Pi.single_apply, hinj.eq_iff, apply_ite]
    simp only [exponent_baseIndex_eq_zero_atEveryPrime Φ.toApAtEveryPrime, pow_zero, one_mul, h1, hθ]
    exact tendsto_const_nhds
  · have h1 : baseHyperplane₂AtEveryPrime Φ l j = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hj ⟨b, h.symm⟩), map_zero, mul_zero]
    rw [h1, map_zero, ← zero_mul ((Φ.z l).G.θ j)]
    refine Tendsto.mul_const _ ?_
    have hp : ‖(p : Φ.C l)‖ < 1 := by
      rw [(Φ.z l).G.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have h2 : Tendsto (fun t => Φ.e t l j) NonprincipalUltrafilter atTop :=
      tendsto_atTop_mono (fun t => yy_largeWeight_atEveryPrime Φ.toApAtEveryPrime t l j hj)
        (tendsto_id.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite))
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp h2

theorem visible_dim_one_and_specialisation_visible₂_atEveryPrime (hI : InAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (l t : ℕ) (y : Φ.J l → Φ.C l) (hy : (Φ.zt t l).IsVisiblePoint₂ y) :
    Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧ ∀ y' : Φ.J l → Φ.C l, y' ≠ 0 →
      Spec p y y' → ∑ j, (Φ.z l).G.θ j * y' j = 0 → (Φ.zt t l).IsVisiblePoint₂ y' := by
  have h := (hI.ab X hG.2.2 _ (Φ.zt t l) (Φ.full l) (Φ.n3 l)).2 (Φ.lev t l) y hy
  exact ⟨h.1, fun y' a b c => (h.2.1 y' a b c).1⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem exists_class_of_visible₂_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) (hz : z.Level) (XX : Finset z.G.CC)
    (hX : z.Reps XX) (w : Fin (M.d + 1) → z.G.CC) (hw : z.IsVisiblePoint₂ w) (k0 : Fin (M.d + 1)) (h0 : w k0 ≠ 0) :
    ∃ x ∈ XX, z.E x k0 k0 ≠ 0 ∧ ∀ k, ∃ la, ∀ j, z.E x j k = la * w j := by
  classical
  obtain ⟨-, XX', hX', hne⟩ := hw
  obtain ⟨x', hx', hat⟩ : ∃ x' ∈ XX', z.BlockHasPointAt x' w := by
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

theorem mem_limitPoints_of_mem_support_atEveryPrime (hG : G0AtEveryPrime X) (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l δ : ℕ)
    (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) (h : IsLimitForm₄AtEveryPrime Φ l δ Ch Cht)
    (hnz : polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0) (y : Φ.J l → Φ.C 0) (h1 : y (Φ.ι0 l a) = 1) (hS : Supp p Ch y)
    (hH : ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) : y ∈ Φ.CrossedVisiblePointLimits a l := by
  classical
  obtain ⟨hF, -, hL⟩ := hI.lim (hyperfilter ℕ) (Φ.C l) _ δ Cht Ch (Φ.z l).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C l)).1) h.1 h.2.2.1
  have hφ1 : Φ.φ0 l (y (Φ.ι0 l a)) ≠ 0 := by rw [h1, map_one]; exact one_ne_zero
  obtain ⟨yt, hyt, hev⟩ := (hL _ _ (tendsto_scaled_hyperplane_baseHyperplane₂_atEveryPrime hNL Φ l) (form_at_embedded_baseHyperplane_ne_zero_atEveryPrime hNL Φ l Ch hnz)).2.2 (fun j => Φ.φ0 l (y j))
    (fun h0 => hφ1 (congrFun h0 _))
    (by rw [← sum_baseHyperplane_mul₂_atEveryPrime] at hH; simpa only [map_sum, map_mul, map_zero] using congrArg (Φ.φ0 l) hH)
    ((((hI.pts (Φ.C l) _ δ Ch hF).2.2.2 (Φ.C 0) (baseFieldAlgHom₂AtEveryPrime hNL Φ l)).2.1 y).1 hS)
  have hytj : ∀ j, Tendsto (fun t => yt t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (y j))) := fun j => tendsto_pi_nhds.1 hyt j
  have hp : ∀ t j, (p : Φ.C l) ^ Φ.e t l j ≠ 0 := fun t j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hna := (hytj _).eventually_ne hφ1
  obtain ⟨x, hx⟩ : ∃ x : Φ.I l, ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisiblePoint₂ (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) ∧
      ∀ b j, Φ.Y l x t j b = Φ.Y l x t (Φ.ι0 l a) b / yt t (Φ.ι0 l a) * yt t j := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [hev, hna, h.2.2.2, Φ.reps l] with t a1 a2 a3 a4
    obtain ⟨y0, b1, b2⟩ := ((a3 (Φ.C l)).2 _ a1.1).1 a1.2.2
    simp only [map_pow, map_natCast] at b2
    have b3 : (Φ.zt t l).IsVisiblePoint₂ fun j => (p : Φ.C l) ^ Φ.e t l j * yt t j :=
      (visible_dim_one_and_specialisation_visible₂_atEveryPrime hI hG Φ l t y0 b1).2 _ (fun h0 => mul_ne_zero (hp t _) a2 (congrFun h0 _)) b2 (by
        rw [← a1.2.1]
        exact Finset.sum_congr rfl fun j _ => by ring)
    have b4 : (p : Φ.C l) ^ Φ.e t l (Φ.ι0 l a) * yt t (Φ.ι0 l a) ≠ 0 := mul_ne_zero (hp t _) a2
    obtain ⟨u, hu, c1, c2⟩ := exists_class_of_visible₂_atEveryPrime hI _ (Φ.full l) (Φ.lev t l) _ a4.2 _ b3 (Φ.ι0 l a) b4
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨x, ?_, fun b j => ?_⟩
    · obtain ⟨la, hla⟩ := c2 (Φ.ι0 l a)
      have h2 : la ≠ 0 := fun h0 => c1 (by rw [hla, h0]; exact zero_mul _)
      have h3 := visible_const_mul_atEveryPrime _ la h2 _ b3
      simp only [← hla] at h3
      exact h3
    · obtain ⟨la, hla⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j b =
          la * ((p : Φ.C l) ^ Φ.e t l j * yt t j) := by
        obtain ⟨la, hla⟩ := c2 (Φ.ι0 l b)
        exact ⟨la, fun j => (Vt.classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x t j b).symm.trans (hla j)⟩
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

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem exists_support_point_at_class₂_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l δ : ℕ)
    (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) (h : IsLimitForm₄AtEveryPrime Φ l δ Ch Cht)
    (hnz : polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0) (x : Φ.I l) (hv : Φ.IsCrossedEventuallyVisible l x a) (hg : Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0) :
    ∃ y : Φ.J l → Φ.C 0, y (Φ.ι0 l a) = 1 ∧ Φ.CrossedPointTendsTo l x y ∧ Supp p Ch y ∧
      ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 := by
  obtain ⟨hF, -, hL⟩ := hI.lim (hyperfilter ℕ) (Φ.C l) _ δ Cht Ch (Φ.z l).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C l)).1) h.1 h.2.2.1
  obtain ⟨b1, ⟨C, b2⟩, -, -, b5, -⟩ := (hB0 X A Φ).1 l x
  have hne := Tt.tt_ne_atEveryPrime Φ hg
  obtain ⟨la, w, hw0, hw, hwH, hwS⟩ := (hL _ _ (tendsto_scaled_hyperplane_baseHyperplane₂_atEveryPrime hNL Φ l) (form_at_embedded_baseHyperplane_ne_zero_atEveryPrime hNL Φ l Ch hnz)).2.1
    (fun t j => Φ.Y l x t j a) (by
      filter_upwards [hne, hv, b5, h.2.2.2] with t a1 a2 a3 a4
      have h0 : (fun j => Φ.Y l x t j a) ≠ 0 := fun h0 => a1 (congrFun h0 _)
      refine ⟨h0, ?_, ((a4 (Φ.C l)).2 _ h0).2 ⟨_, a2, ?_⟩⟩
      · have h1 := ((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.2.2 _ a3).2.1 (Φ.ι0 l a)
        simp only [Vt.classMatrix_rep_eq_pow_mul_atEveryPrime] at h1
        have h2 : ∑ j, (Φ.z l).G.θ j * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a) = 0 := h1
        rw [← h2]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp only [Vt.classMatrix_rep_eq_pow_mul_atEveryPrime, map_pow, map_natCast]
        exact fun _ _ _ hf => hf)
  have hwj : ∀ j, Tendsto (fun t => la t * Φ.Y l x t j a) NonprincipalUltrafilter (𝓝 (w j)) := fun j => tendsto_pi_nhds.1 hw j
  have hE : Φ.φ0 l (Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a) ≠ 0 := (map_ne_zero _).2 hg
  have hla : Tendsto la NonprincipalUltrafilter (𝓝 (w (Φ.ι0 l a) / Φ.φ0 l (Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a))) :=
    ((hwj _).div (b1 a a) hE).congr' (hne.mono fun t ht => mul_div_cancel_right₀ _ ht)
  have hc : w (Φ.ι0 l a) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hla
    refine hw0 (funext fun j => tendsto_nhds_unique (hwj j) ?_)
    exact hla.zero_mul_isBoundedUnder_le ⟨C, b2.mono fun t ht => ht j a⟩
  obtain ⟨-, hS, hpt⟩ := (hI.pts (Φ.C l) _ δ Ch hF).2.2.2 (Φ.C 0) (baseFieldAlgHom₂AtEveryPrime hNL Φ l)
  obtain ⟨μ, y0, hy0⟩ := hpt (baseHyperplane₂AtEveryPrime Φ l) w hnz hwH hwS
  have hy1 : ∀ j, w j = μ * Φ.φ0 l (y0 j) := fun j => congrFun hy0 j
  have hμ : μ ≠ 0 := fun h0 => hc (by rw [hy1, h0, zero_mul])
  have hya : y0 (Φ.ι0 l a) ≠ 0 := fun h0 => hc (by rw [hy1, h0, map_zero, mul_zero])
  have hya' : Φ.φ0 l (y0 (Φ.ι0 l a)) ≠ 0 := (map_ne_zero _).2 hya
  have hφ : ∀ j, Φ.φ0 l (y0 j / y0 (Φ.ι0 l a)) = (w (Φ.ι0 l a))⁻¹ * w j := fun j => by
    rw [map_div₀, hy1, hy1]
    field_simp
  have h1 : (fun j => y0 j / y0 (Φ.ι0 l a)) (Φ.ι0 l a) = 1 := div_self hya
  refine ⟨fun j => y0 j / y0 (Φ.ι0 l a), h1, (Tt.tt_at_atEveryPrime Φ hI hg h1).2 fun j => ?_, (hS _).2 ?_, ?_⟩
  · rw [hφ, mul_comm, ← div_eq_mul_inv]
    refine ((hwj j).div (hwj _) hc).congr' ?_
    filter_upwards [(hwj _).eventually_ne hc] with t ht
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul ht)
  · have h2 := supp_const_mul₂ Ch _ (inv_ne_zero hc) w hwS
    simp only [← hφ] at h2
    exact h2
  · rw [← sum_baseHyperplane_mul₂_atEveryPrime Φ l fun j => y0 j / y0 (Φ.ι0 l a)]
    apply (Φ.φ0 l).injective
    simp only [map_sum, map_mul, hφ, map_zero]
    rw [← mul_zero (w (Φ.ι0 l a))⁻¹, ← hwH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem limitForm_support_and_limitPoints_atEveryPrime (hI : InAtEveryPrime p) (hDec : WeightZeroOneDecompositionAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p)
    (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)), SplitsOnHyperplanes p (Φ.C 0) δ Ch ∧ HasAlgebraicCoefficients p Ch ∧
      (∀ y, y ∈ Φ.CrossedVisiblePointLimits a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) ∧
      (∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p Ch y → ∃ j, y (Φ.ι0 l j) ≠ 0) ∧
      (∀ y ∈ Φ.CrossedVisiblePointLimits a l, ∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧ polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0 ∧
      ∀ x : Φ.I l, Φ.IsCrossedEventuallyVisible l x a → Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.CrossedVisiblePointLimits a l, Φ.CrossedPointTendsTo l x y := by
  obtain ⟨δ, Ch, Cht, h⟩ := exists_isLimitForm₄_atEveryPrime hI hDec hNL hG Φ l
  have hF := limitForm_splits_on_hyperplanes₃_atEveryPrime hI Φ l δ Ch Cht h
  have hB := Vt.exists_baseCoord_ne_zero_of_mem_support_atEveryPrime Φ hI hB0 l δ Ch Cht (visible_dim_one_and_specialisation_visible₂_atEveryPrime hI hG Φ l) h.1 h.2.2.1
    (h.2.2.2.mono fun t ht => ⟨(ht ℂ_[p]).1, fun y hy hS => ((ht ℂ_[p]).2 y hy).1 hS⟩)
  have hnz := form_at_baseHyperplane_ne_zero_atEveryPrime hI Φ l δ Ch hF hB
  have hD : ∀ y, y ∈ Φ.CrossedVisiblePointLimits a l ↔
      y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 := fun y => by
    refine ⟨?_, fun ⟨a1, a2, a3⟩ => mem_limitPoints_of_mem_support_atEveryPrime hG hI hNL hB0 Φ a l δ Ch Cht h hnz y a1 a2 a3⟩
    rintro ⟨h1, x, hv, hat⟩
    obtain ⟨hg, -, hu, -⟩ := ((hB0 X A Φ).1 l x).2.2.1 a y hat h1
    obtain ⟨y', b1, b2, b3, b4⟩ := exists_support_point_at_class₂_atEveryPrime hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    rw [← hu y' b2 b1]
    exact ⟨b1, b3, b4⟩
  refine ⟨δ, Ch, hF, h.2.1, hD, hB, fun y hy => ?_, hnz, fun x hv hg => ?_⟩
  · obtain ⟨h1, hS, hH⟩ := (hD y).1 hy
    exact isAlgebraic_of_mem_support_baseHyperplane_atEveryPrime hI Φ l δ Ch hF hnz y hS hH _ h1
  · obtain ⟨y, b1, b2, -⟩ := exists_support_point_at_class₂_atEveryPrime hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    exact ⟨y, ⟨b1, x, hv, b2⟩, b2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem limitPointProperties_of_hypotheses_atEveryPrime (hI : InAtEveryPrime p) (hDec : WeightZeroOneDecompositionAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p := by
  intro X A hG Φ a l
  obtain ⟨δ, Ch, hF, hK, hD, hB, hAlg, -, hAt⟩ := limitForm_support_and_limitPoints_atEveryPrime hI hDec hNL hB0 X A hG Φ a l
  refine ⟨hAt, fun y hy => ?_⟩
  obtain ⟨hy1, hyS, hyH⟩ := (hD y).1 hy
  have hnc : ∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C' := by
    by_contra hc
    push Not at hc
    choose c hc' using fun j => ((Φ.z 0).G.memIffMemRangeEmbedding _).1 (hc j)
    have h0 := theta_linearIndependent_io (Φ.z 0).G c (by simpa only [hc'] using hyH)
    have h1 := hc' a
    rw [h0, hy1] at h1
    simp at h1
  obtain ⟨j0, hj0⟩ := hnc
  have hdim := hI.dim (Φ.C 0) ((Φ.M l).d + 1) δ Ch y hF hyS
  have hgen := hI.gen (Φ.C 0) ((Φ.M l).d + 1) y (hdim.2.1 hK)
    ⟨Φ.ι0 l j0, Φ.ι0 l a, fun c hc => hj0 (by
      rw [hy1, div_one] at hc
      exact ((Φ.z 0).G.memIffMemRangeEmbedding _).2 ⟨c, hc.symm⟩)⟩
  refine ⟨?_, hgen.1, hgen.2.1, ⟨j0, hj0⟩, hyH, hAlg y hy, ?_⟩
  · intro e he K _ _ f τ τ' hτ hf hτ' hθ
    exact Vt.conjugate_mem_limitPoints₂_atEveryPrime Φ hI a l δ Ch hF hK hD hy he K f τ τ' hτ hf hτ' hθ
  · intro y' hS h0
    by_contra hne
    obtain ⟨j, hj⟩ := hB y' hne ((hdim.2.2 ℂ_[p] y' hne).2 hK hS)
    exact hj (h0 j)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end
