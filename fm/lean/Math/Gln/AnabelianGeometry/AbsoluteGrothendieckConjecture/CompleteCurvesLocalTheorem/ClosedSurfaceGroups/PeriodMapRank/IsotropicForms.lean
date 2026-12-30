import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.WeightOneKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Cof (pow_dvd_iff_toZModPow_eq_zero₃ restrict_mem_weightHom_of_le)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem symplectic_form_eq_sum_form_mul_sub {F : Type} [Group F] {V : Subgroup F} {g h : ℕ} (a b : Fin g → V) (f : F → Fin h → ℤ_[p])
    (c c' : Fin h → ℂ_[p]) : ∑ i, ∑ l, c i * c' l * GaussFieldAbelConverse.zc p (AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => f y i) fun y => f y l) =
      ∑ n, (form c (f (a n)) * form c' (f (b n)) - form c (f (b n)) * form c' (f (a n))) := by
  simp only [AbsoluteGrothendieck.SecondMomentModules.om, form, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, map_mul]
  ring

theorem r1_iso (hE : ClosedGroupDataExist₂ p) {X : Ctx p} {M : Mod X} (z : Pt M) {g : ℕ} {a b : Fin g → M.V}
    (hab : SurfSys p M.V g a b) (j k : Fin (M.d + 1)) :
    ∑ i, ∑ l, z.c j i * z.c k l * GaussFieldAbelConverse.zc p (AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => M.ab y i) fun y => M.ab y l) = 0 := by
  have hG := X.hyp.1
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p X.H0 X.F X.ρ X.g X.α X.β hG.2.1 hG.2.2.1 X.hyp.2.1 hG.2.2.2.2.1 X.hyp.2.2
  obtain ⟨H1, hH1o, h10, -, hom⟩ :=
    AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p X.H0 X.F X.ρ hG Ph X.g gen pr ρt e hLS M.V (isOpen_moduleSubgroup M) g a b hab
  obtain ⟨act, -, -, -, -, -, -, -, hGo, -, -, hGr⟩ := (((hE.2.2.2 X).2.2 M).2.2.2.2 z).2
  refine AbsoluteGrothendieck.W80.Ps.ps_tate hG.1 (H1 ⊓ act.G) (by rw [Subgroup.coe_inf]; exact hH1o.inter hGo) _ fun τ hτ => ?_
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hτ
  have e1 := symplectic_form_eq_sum_form_mul_sub a b (fun y => M.ab (X.ρ ⟨τ, h10 h1⟩ y)) (z.c j) (z.c k)
  have e2 := fun i l => hom ⟨τ, h10 h1⟩ h1 _ _ (isHom_ab_coordinate M i) (isHom_ab_coordinate M l)
  have e3 := fun (v : M.V) => hGr ⟨τ, h10 h1⟩ h2 v v.2
  simp only [e2, e3, map_mul] at e1
  have e4 : GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p]) = chi p (τ : padicAbsGaloisGroup p) := rfl
  rw [e4] at e1
  refine mul_left_cancel₀ (AbsoluteGrothendieck.W80.Ps.ps_chi_ne (τ : padicAbsGaloisGroup p)) ?_
  have hf : ∀ x : ℂ_[p], (τ : padicAbsGaloisGroup p) • x = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] τ x := fun _ => rfl
  conv_lhs => rw [symplectic_form_eq_sum_form_mul_sub]
  simp only [hf] at e1
  simp only [hf, map_sum, map_sub, map_mul, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => by ring) (e1.symm.trans ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
