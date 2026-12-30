import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement

namespace AbsoluteGrothendieck.W77.ClassesAtPoint
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nonprincipalUltrafilter_le_atTop : (NonprincipalUltrafilter : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem cl_ev_const {P : Prop} (h : ∀ᶠ _t in NonprincipalUltrafilter, P) : P := by
  obtain ⟨_, h⟩ := h.exists
  exact h

theorem cl_eqOfTendstoConst {E : Type} [NormedAddCommGroup E] {a b : E} (h : Tendsto (fun _ : ℕ => a) NonprincipalUltrafilter (𝓝 b)) :
    a = b := tendsto_nhds_unique tendsto_const_nhds h

theorem cl_pow_neg : Tendsto (fun t : ℕ => (p : ℝ) ^ (-(t : ℝ))) NonprincipalUltrafilter (𝓝 0) := by
  refine Tendsto.mono_left ?_ nonprincipalUltrafilter_le_atTop
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)
  have h2 : Tendsto (fun t : ℕ => ((p : ℝ) ^ (t : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ hp).comp tendsto_natCast_atTop_atTop
  have h3 := (tendsto_inv_atTop_zero).comp h2
  refine h3.congr fun t => ?_
  simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ p)]

theorem cl_beta_add {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem cl_beta_sub {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  have h := cl_beta_add z (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem cl_beta_zero {X : Ctx p} {M : Mod X} (z : Pt M) : z.β 0 = 0 := by
  have h := cl_beta_sub z 0 0
  rwa [sub_self, sub_self] at h

theorem cl_beta_inj (hI : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a b : M.B} (h : z.β a = z.β b) :
    a = b := by
  obtain ⟨-, ⟨c, hc, hb⟩, -⟩ := hI X M z
  have h1 := hb (a - b)
  rw [cl_beta_sub, h, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

section Sc0
variable {X : Ctx p} {M : Mod X} (z : Pt M) (e : Fin (M.d + 1) → ℕ) (he : ∀ j, e j = 0)
include he

theorem cl_sc_c : (sc z e).c = z.c := by
  funext l; simp [sc, he]
theorem cl_sc_beta : (sc z e).β = z.β := by
  funext a; simp only [Pt.β]; rw [cl_sc_c z e he]; rfl
theorem cl_sc_eta : (sc z e).eta = z.eta := by
  funext x
  show (sc z e).G.hy ((sc z e).G.PP (sc z e).β x) = _
  rw [cl_sc_beta z e he]; rfl
theorem cl_sc_K : (sc z e).K = z.K := by
  funext x
  show KK (sc z e).β (M.T.map (onS (sc z e).G.io (sc z e).β)) _ x = _
  rw [cl_sc_beta z e he]; rfl
theorem cl_sc_m : (sc z e).m = z.m := by
  funext x; simp only [Pt.m]; rw [cl_sc_K z e he]; rfl
theorem cl_sc_E : (sc z e).E = z.E := by
  funext x j k
  show (sc z e).G.frm ((sc z e).c j) (fun i => (sc z e).eta x i k) = _
  rw [cl_sc_c z e he, cl_sc_eta z e he]; rfl
theorem cl_sc_Cl : (sc z e).Cl = z.Cl := by
  funext x; simp only [Pt.Cl]; rw [cl_sc_m z e he]
theorem cl_sc_Reps : (sc z e).Reps = z.Reps := by
  funext XX; simp only [Pt.Reps]; rw [cl_sc_Cl z e he, cl_sc_beta z e he]; rfl
theorem cl_sc_At : (sc z e).HasBlockPointAt = z.HasBlockPointAt := by
  funext x y; simp only [Pt.HasBlockPointAt]; rw [cl_sc_eta z e he, cl_sc_E z e he]; rfl
theorem cl_sc_etaAt : (sc z e).etaAt = z.etaAt := by
  funext XX y i k
  unfold Pt.etaAt
  rw [cl_sc_At z e he, cl_sc_m z e he, cl_sc_eta z e he]; rfl
theorem cl_sc_Vis : (sc z e).IsVisible₂ = z.IsVisible₂ := by
  funext y
  show (y ≠ 0 ∧ ∃ XX : Finset z.G.CC, (sc z e).Reps XX ∧ (sc z e).etaAt XX y ≠ 0) = _
  rw [cl_sc_Reps z e he, cl_sc_etaAt z e he]; rfl
theorem cl_sc_eq : sc z e = z := by
  obtain ⟨c, cw, ci, G⟩ := z
  simp only [sc]
  congr 1
  funext l; simp [he]
end Sc0

end
end AbsoluteGrothendieck.W77.ClassesAtPoint
