import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs

namespace AbsoluteGrothendieck.W77.ClassesAtPoint
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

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

theorem cl_beta_inj_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {a b : M.B} (h : z.β a = z.β b) :
    a = b := by
  obtain ⟨-, ⟨c, hc, hb⟩, -⟩ := hI X M z
  have h1 := hb (a - b)
  rw [cl_beta_sub_atEveryPrime, h, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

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

theorem cl_sc_K_atEveryPrime : (scAtEveryPrime z e).K = z.K := by
  funext x
  show KK (scAtEveryPrime z e).β (M.T.map (onS (scAtEveryPrime z e).G.io (scAtEveryPrime z e).β)) _ x = _
  rw [cl_sc_beta_atEveryPrime z e he]; rfl

theorem cl_sc_m_atEveryPrime : (scAtEveryPrime z e).m = z.m := by
  funext x; simp only [PtAtEveryPrime.m]; rw [cl_sc_K_atEveryPrime z e he]; rfl

theorem cl_sc_E_atEveryPrime : (scAtEveryPrime z e).E = z.E := by
  funext x j k
  show (scAtEveryPrime z e).G.frm ((scAtEveryPrime z e).c j) (fun i => (scAtEveryPrime z e).eta x i k) = _
  rw [cl_sc_c_atEveryPrime z e he, cl_sc_eta_atEveryPrime z e he]; rfl

theorem cl_sc_Cl_atEveryPrime : (scAtEveryPrime z e).Cl = z.Cl := by
  funext x; simp only [PtAtEveryPrime.Cl]; rw [cl_sc_m_atEveryPrime z e he]

theorem cl_sc_Reps_atEveryPrime : (scAtEveryPrime z e).Reps = z.Reps := by
  funext XX; simp only [PtAtEveryPrime.Reps]; rw [cl_sc_Cl_atEveryPrime z e he, cl_sc_beta_atEveryPrime z e he]; rfl

theorem cl_sc_At_atEveryPrime : (scAtEveryPrime z e).HasBlockPointAt = z.HasBlockPointAt := by
  funext x y; simp only [PtAtEveryPrime.HasBlockPointAt]; rw [cl_sc_eta_atEveryPrime z e he, cl_sc_E_atEveryPrime z e he]; rfl

theorem cl_sc_etaAt_atEveryPrime : (scAtEveryPrime z e).etaAt = z.etaAt := by
  funext XX y i k
  unfold PtAtEveryPrime.etaAt
  rw [cl_sc_At_atEveryPrime z e he, cl_sc_m_atEveryPrime z e he, cl_sc_eta_atEveryPrime z e he]; rfl

theorem cl_sc_Vis_atEveryPrime : (scAtEveryPrime z e).IsVisible₂ = z.IsVisible₂ := by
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

end AbsoluteGrothendieck.W77.ClassesAtPoint
