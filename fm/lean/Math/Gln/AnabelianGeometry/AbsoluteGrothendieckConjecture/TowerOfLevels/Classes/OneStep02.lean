import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LevelZero02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  unfold form
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  simp

theorem cl_frm_ι {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (j : Fin (M.d + 1))
    (y : Fin M'.h → z'.G.CC) : z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    rw [← cl_form_single (z'.c (s.ι j)) i', s.hc]; rfl
  simp only [GaussField₂.frm, Step.πC, h1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, GaussField₂.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem cl_frm_φ {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (c : Fin M.h → ℂ_[p])
    (y : Fin M.h → z.G.CC) : s.φ (z.G.frm c y) = ∑ i, z'.G.io (c i) * s.φ (y i) := by
  simp only [GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding]

theorem cl_frm_norm {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (y : Fin h → G.CC) (B : ℝ) (hy : ∀ i, ‖y i‖ ≤ B) :
    ‖G.frm c y‖ ≤ (∑ i, ‖c i‖) * B := by
  unfold GaussField₂.frm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, G.io_norm]
  exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)

theorem cl_tφ {K L : Type} [NormedField K] [NormedField L] (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) {f : ℕ → K}
    {a : K} (h : Tendsto f NonprincipalUltrafilter (𝓝 a)) : Tendsto (fun t => φ (f t)) NonprincipalUltrafilter (𝓝 (φ a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  simpa only [← map_sub, hφ] using h

variable {X : Ctx p} {A : Arith X} (Φ : Fam A)

theorem cl_φ0_norm : ∀ (l : ℕ) (a : Φ.C 0), ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    show ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, cl_φ0_norm l a]

theorem cl_par (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x', (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t) := by
  refine (Filter.eventually_all.mpr (Φ.limitVector_eventually l)).mono fun t h x' => ?_
  obtain ⟨κ0, a, h1, h2⟩ := h x'
  refine ⟨κ0, h1, (p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x', ?_⟩
  have h3 : (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x') =
      (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a) - (Φ.zt t l).β (Φ.clu l x') := cl_beta_sub _ _ _
  rw [h3, add_sub]
  dsimp only at h2
  exact eq_sub_of_add_eq h2

theorem cl_stepbd (l : ℕ) (t : ℕ) (x' : Φ.I (l + 1)) (μ C : ℝ) (hF : (Φ.st t l).Fine μ C)
    (hc : (Φ.zt t (l + 1)).Cl (Φ.rep (l + 1) x' t))
    (hp : (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t)) (j : Φ.J l) (b : Φ.J 0) :
    ‖Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)‖ ≤ (∑ i, ‖(Φ.z l).c j i‖) * μ := by
  have h1 := (hF.2.2.2.2.2 _ _ hc hp).1
  simp only [Fam.Y, Fam.et]
  erw [cl_frm_ι (Φ.s l), cl_frm_φ (Φ.s l), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, (Φ.z (l + 1)).G.io_norm]
  exact mul_le_mul_of_nonneg_left (h1 i (Φ.ι0 l b)) (norm_nonneg _)

theorem cl_step (l : ℕ) (x' : Φ.I (l + 1)) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)) NonprincipalUltrafilter (𝓝 0) := by
  have hK : Tendsto (fun t : ℕ => (∑ i, ‖(Φ.z l).c j i‖) * (p : ℝ) ^ (-(t : ℝ))) NonprincipalUltrafilter (𝓝 0) := by
    simpa using cl_pow_neg.const_mul (∑ i, ‖(Φ.z l).c j i‖)
  refine squeeze_zero_norm' ?_ hK
  refine ((cl_repCl Φ (l + 1)).and (cl_par Φ l)).mono fun t h => ?_
  obtain ⟨μ, C, hμ, hF⟩ := Φ.fine t l
  refine (cl_stepbd Φ l t x' μ C hF (h.1 x') (h.2 x') j b).trans ?_
  exact mul_le_mul_of_nonneg_left hμ (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cl_lim : ∀ (l : ℕ) (x : Φ.I l) (a b : Φ.J 0),
    Tendsto (fun t => Φ.Y l x t (Φ.ι0 l a) b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b)))
  | 0, x, a, b => by
    simp only [show Φ.ι0 0 a = a from rfl, limit_coord_level_zero_eq]
    exact tendsto_const_nhds
  | l + 1, x, a, b => by
    have h1 := cl_step Φ l x (Φ.ι0 l a) b
    have h2 := cl_tφ (Φ.s l).φ (Φ.s l).φ_norm (cl_lim l (Φ.par l x) a b)
    have h3 := h1.add h2
    simp only [sub_add_cancel, zero_add] at h3
    exact h3

theorem cl_bdd : ∀ (l : ℕ) (x : Φ.I l), ∃ C : ℝ, ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, ‖Φ.Y l x t j b‖ ≤ C
  | 0, x => ⟨∑ j, ∑ b, ‖Φ.EtaCoordinatesAtLevelZero x j b‖, Eventually.of_forall fun t j b => by
      rw [limit_coord_level_zero_eq]
      exact (Finset.single_le_sum (fun b _ => norm_nonneg (Φ.EtaCoordinatesAtLevelZero x j b)) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun j => ∑ b, ‖Φ.EtaCoordinatesAtLevelZero x j b‖) (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ j))⟩
  | l + 1, x => by
    refine ⟨∑ j, (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cH (Φ.M l)), ?_⟩
    refine (cl_repCl Φ (l + 1)).mono fun t h j b => ?_
    refine (cl_frm_norm _ _ _ _ fun i => Φ.hi t l _ (h x) i (Φ.ι0 l b)).trans ?_
    exact Finset.single_le_sum (f := fun j => (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cH (Φ.M l)))
      (fun j _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (Finset.mem_univ j)

end
end AbsoluteGrothendieck.LevelTower.Cl
