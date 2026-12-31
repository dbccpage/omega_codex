import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.UltrafilterLimits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem cl_beta_sub_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  have h := cl_beta_add_atEveryPrime z (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem cl_beta_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by
  have h := cl_beta_sub_atEveryPrime z 0 0
  rwa [sub_self, sub_self] at h

section Sc0
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (e : Fin (M.d + 1) → ℕ) (he : ∀ j, e j = 0)
include he

theorem cl_sc_c_atEveryPrime : (scAtEveryPrime z e).c = z.c := by
  funext l; simp [scAtEveryPrime, he]

theorem cl_sc_beta_atEveryPrime : (scAtEveryPrime z e).β = z.β := by
  funext a; simp only [PtAtEveryPrime.β]; rw [cl_sc_c_atEveryPrime z e he]; rfl

theorem cl_sc_eta_atEveryPrime : (scAtEveryPrime z e).eta = z.eta := by
  funext x
  show (scAtEveryPrime z e).G.hy ((scAtEveryPrime z e).G.PP (scAtEveryPrime z e).β x) = _
  rw [cl_sc_beta_atEveryPrime z e he]; rfl

theorem cl_sc_m_atEveryPrime : (scAtEveryPrime z e).m = z.m := by
  obtain ⟨c, h1, h2, G⟩ := z
  have h : (fun l => (p : ℂ_[p]) ^ e l • c l) = c := cl_sc_c_atEveryPrime ⟨c, h1, h2, G⟩ e he
  have key : ∀ c' h1' h2', c' = c → PtAtEveryPrime.m (M := M) ⟨c', h1', h2', G⟩ = PtAtEveryPrime.m (M := M) ⟨c, h1, h2, G⟩ := by
    rintro _ _ _ rfl
    rfl
  exact key _ _ _ h

theorem cl_sc_E_atEveryPrime : (scAtEveryPrime z e).E = z.E := by
  funext x j k
  show (scAtEveryPrime z e).G.frm ((scAtEveryPrime z e).c j) (fun i => (scAtEveryPrime z e).eta x i k) = _
  rw [cl_sc_c_atEveryPrime z e he, cl_sc_eta_atEveryPrime z e he]; rfl

theorem cl_sc_Cl_atEveryPrime : (scAtEveryPrime z e).Cl = z.Cl := by
  funext x; simp only [PtAtEveryPrime.Cl]; rw [cl_sc_m_atEveryPrime z e he]

theorem cl_sc_Reps_atEveryPrime : (scAtEveryPrime z e).Reps = z.Reps := by
  funext XX; simp only [PtAtEveryPrime.Reps]; rw [cl_sc_Cl_atEveryPrime z e he, cl_sc_beta_atEveryPrime z e he]; rfl

theorem cl_sc_At_atEveryPrime : (scAtEveryPrime z e).BlockHasPointAt = z.BlockHasPointAt := by
  funext x y; simp only [PtAtEveryPrime.BlockHasPointAt]; rw [cl_sc_eta_atEveryPrime z e he, cl_sc_E_atEveryPrime z e he]; rfl

theorem cl_sc_etaAt_atEveryPrime : (scAtEveryPrime z e).etaAt = z.etaAt := by
  funext XX y i k
  unfold PtAtEveryPrime.etaAt
  rw [cl_sc_At_atEveryPrime z e he, cl_sc_m_atEveryPrime z e he, cl_sc_eta_atEveryPrime z e he]; rfl

theorem cl_sc_Vis_atEveryPrime : (scAtEveryPrime z e).IsVisiblePoint₂ = z.IsVisiblePoint₂ := by
  funext y
  show (y ≠ 0 ∧ ∃ XX : Finset z.G.CC, (scAtEveryPrime z e).Reps XX ∧ (scAtEveryPrime z e).etaAt XX y ≠ 0) = _
  rw [cl_sc_Reps_atEveryPrime z e he, cl_sc_etaAt_atEveryPrime z e he]; rfl

theorem cl_sc_eq_atEveryPrime : scAtEveryPrime z e = z := by
  obtain ⟨c, cw, ci, G⟩ := z
  simp only [scAtEveryPrime]
  congr 1
  funext l; simp [he]

end Sc0

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section St
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

theorem cluster_add_beta_pow_smul_atEveryPrime {x' : z'.G.CC} {κ : z.G.CC} (h : s.Clu x' κ) (a : M.B) :
    s.Clu x' (κ + z.β ((p : ℤ_[p]) ^ s.k • a)) := by
  obtain ⟨κ0, a1, h1, rfl⟩ := h
  refine ⟨κ0, a1 + a, h1, ?_⟩
  rw [smul_add, cl_beta_add_atEveryPrime]; ring

theorem exists_eq_add_beta_of_cluster₂_atEveryPrime {μ C : ℝ} (hF : s.Fine μ C) {x' : z'.G.CC} {κ1 κ2 : z.G.CC} (hc : z'.Cl x')
    (h1 : s.Clu x' κ1) (h2 : s.Clu x' κ2) : ∃ a : M.B, κ2 = κ1 + z.β ((p : ℤ_[p]) ^ s.k • a) := by
  obtain ⟨κ0, a1, n1, rfl⟩ := h1
  obtain ⟨κ0', a2, n2, rfl⟩ := h2
  obtain ⟨κ, nκ, hκ⟩ := hF.2.2.2.1 x' hc
  have d1 : ‖x' - s.φ κ0‖ ≤ μ := (n1.2 κ nκ.1).trans hκ
  have d2 : ‖x' - s.φ κ0'‖ ≤ μ := (n2.2 κ nκ.1).trans hκ
  have d3 : ‖κ0 - κ0'‖ ≤ μ := by
    rw [← s.φ_norm, map_sub]
    have : s.φ κ0 - s.φ κ0' = -(x' - s.φ κ0) + (x' - s.φ κ0') := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ d2)
    rwa [norm_neg]
  obtain ⟨a3, ha3⟩ := hF.2.1 κ0 κ0' n1.1 n2.1 d3
  refine ⟨a3 + a2 - a1, ?_⟩
  rw [ha3, smul_sub, smul_add, cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime]; ring

end St

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_frm_ι_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (j : Fin (M.d + 1))
    (y : Fin M'.h → z'.G.CC) : z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    rw [← cl_form_single (z'.c (s.ι j)) i', s.hc]; rfl
  simp only [GF.frm, StepAtEveryPrime.πC, h1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, GF.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem cl_frm_φ_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (c : Fin M.h → ℂ_[p])
    (y : Fin M.h → z.G.CC) : s.φ (z.G.frm c y) = ∑ i, z'.G.io (c i) * s.φ (y i) := by
  simp only [GF.frm, map_sum, map_mul, s.mapCompEmbedding]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

end
