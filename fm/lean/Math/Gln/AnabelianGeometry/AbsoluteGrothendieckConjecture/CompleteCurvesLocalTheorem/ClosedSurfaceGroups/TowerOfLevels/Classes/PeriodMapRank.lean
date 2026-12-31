import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PeriodMapHomomorphism

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.S0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_linearIndependent_periods₂ (hH : EtaExistsUnique p) (hC : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) (hl : z.Level)
    (x : z.G.CC) (hx : z.Cl x) (Q : z.G.De → Prop) (hQ : z.G.HoldsOnOpenGaussSubgroup Q) :
    ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ] := by
  classical
  by_contra hcon
  obtain ⟨hG, hEu, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  apply hl x hx
  by_cases h0 : ∀ σ, Q σ → z.P x σ = 0
  · exact hy_eq_zero_of_Ev_eq_zero hH z.G _ hG (Ev_mono₂ z.G hQ fun σ hσ => (h0 σ hσ).symm)
  push Not at h0
  obtain ⟨σ0, hσ0, ha⟩ := h0
  set a := z.P x σ0 with hadef
  have key : ∀ (i j : Fin M.h) (k : Fin (M.d + 1)), z.G.zp (a i) * z.eta x j k = z.G.zp (a j) * z.eta x i k := by
    intro i j k
    let π : (Fin M.h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) :=
      LinearMap.pi fun _ => a i • LinearMap.proj j - a j • LinearMap.proj i
    have hπ : ∀ (b : Fin M.h → ℤ_[p]) (t : Fin 1), π b t = a i * b j - a j * b i := fun b t => by simp [π]
    obtain ⟨h1, h2⟩ := ((hH _ _ z.G).2.1 _ hG).2.2.2.1 1 π
    have h3 := hy_eq_zero_of_Ev_eq_zero hH z.G _ h1 (Ev_mono₂ z.G hQ fun τ hτ => by
      funext t
      rw [hπ, minor_eq_zero_of_not_linearIndependent (fun hi => hcon ⟨σ0, τ, hσ0, hτ, hi⟩)]
      rfl)
    have h4 := h2 0 k
    rw [h3] at h4
    simp only [hπ, Pi.single_apply, mul_ite, mul_one, mul_zero, map_sub, apply_ite z.G.zp, map_zero, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.zero_apply] at h4
    exact sub_eq_zero.1 h4.symm
  have hβ : z.β a ≠ 0 := fun h => ha (sz_beta_inj hC z (h.trans (by simp [Pt.β, form])))
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ha
  funext i k
  have h5 : z.β a * z.eta x i k = z.G.zp (a i) * ∑ j, z.G.θ j * z.E x j k := by
    simp only [Pt.β, Pt.E, GF.frm, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have := key i l k
    simp only [GF.zp, RingHom.comp_apply] at this ⊢
    linear_combination (-(z.G.θ j * z.G.io (z.c j l))) * this
  rw [hEu k, mul_zero] at h5
  exact (mul_eq_zero.1 h5).resolve_left hβ

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.S0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_zero_of_equivariant₂ {X : Ctx p} {M : Mod X} {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab)
    (F : padicRationalSpace p M.h →+ ℂ_[p]) (hF : Continuous F) (hs : ∀ σ ∈ act.G, ∀ a, F (act σ a) = σ • F a) :
    M.ClosedFormHasWeight 0 fun i => F (Pi.single i 1) := by
  have e : (fun v : M.V => form (fun i => F (Pi.single i 1)) (M.ab v)) = fun v : M.V => F (toV p (M.ab v)) :=
    funext fun v => (continuous_addHom_toV_eq_form F hF _).symm
  unfold Mod.ClosedFormHasWeight
  rw [e]
  refine ⟨act.G, act.G_open, hP.1, ⟨hF.comp (continuous_pi fun i => ?_), fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · exact continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1)
  · rw [← map_add]
    refine congrArg F (funext fun i => ?_)
    have := (hP.2.2.1 i).2 u u.2 v v.2
    simp only [toV, Subgroup.coe_mul, Pi.add_apply, this, PadicInt.coe_add]
  · have e2 : toV p (M.ab (X.ρ σ u)) = act σ (toV p (M.ab u)) := funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    simp only [zpow_zero, Units.val_one, map_one, one_mul]
    rw [e2, hs σ hσ]

theorem eq_zero_of_forms_eq_zero₂ (hEx : ClosedGroupDataExist₂ p) {X : Ctx p} {M : Mod X} (z : Pt M) (y : Fin M.h → z.G.CC)
    (h1 : ∀ j, z.G.frm (z.c j) y = 0) (h0 : ∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → z.G.frm c y = 0) : y = 0 := by
  classical
  obtain ⟨act, c, up, U, hP, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, hcc, huc, -, -, hus, hind⟩ := hB.1
  have hci : ∀ j i, c j (Pi.single i 1) = z.c j i := fun j i => by
    have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [toV]
      · simp [toV, hk]
    rw [e, hc]
    simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]
  let v : Fin (M.d + 1) ⊕ Fin M.e → Fin M.h → ℂ_[p] := Sum.elim z.c fun l i => up l (Pi.single i 1)
  have hv : LinearIndependent ℂ_[p] v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgi : ∀ i, ∑ j, g (Sum.inl j) * z.c j i + ∑ l, g (Sum.inr l) * up l (Pi.single i 1) = 0 := fun i => by
      have := congrFun hg i
      simpa [v, Fintype.sum_sum_type, Finset.sum_apply] using this
    obtain ⟨e1, e2⟩ := hind (fun j => g (Sum.inl j)) (fun l => g (Sum.inr l)) fun a => by
      have a1 : ∀ j, c j a = _ := fun j => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hcc j) a
      have a2 : ∀ l, up l a = _ := fun l => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (up l) (huc l) a
      simp only [a1, a2, hci, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin M.e))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrArg (fun t => algebraMap ℚ_[p] ℂ_[p] (a i) * t) (hgi i)
      simp only [mul_add, Finset.mul_sum, mul_zero] at this
      simpa only [mul_left_comm] using this
    rintro (j | l)
    · exact congrFun e1 j
    · exact congrFun e2 l
  have htop := hv.span_eq_top_of_card_eq_finrank (by simp)
  have hall : ∀ c' ∈ Submodule.span ℂ_[p] (Set.range v), z.G.frm c' y = 0 := by
    intro c' hc'
    induction hc' using Submodule.span_induction with
    | mem c' hc' =>
      obtain ⟨j | l, rfl⟩ := hc'
      · exact h1 j
      · exact h0 _ (weight_zero_of_equivariant₂ hP (up l) (huc l) fun σ hσ a => hus σ hσ l a)
    | zero => simp [GF.frm]
    | add a b _ _ ha hb =>
      simp only [GF.frm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul t a _ ha =>
      simp only [GF.frm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at ha ⊢
      rw [ha, mul_zero]
  funext i
  have := hall (Pi.single i 1) (htop ▸ Submodule.mem_top)
  simpa [GF.frm, Pi.single_apply, apply_ite z.G.io] using this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.S0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eta_eq_rank_one (hEx : ClosedGroupDataExist₂ p) (hC : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) (x : z.G.CC)
    (hx : z.Cl x) (ρ : z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (hρ : ρ ≠ 0) (hy : y ≠ 0)
    (hE : ∀ j k, z.E x j k = ρ * y j * y k) :
    ∃ (r : z.G.CC) (Y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * Y i * z.G.frm (z.c k) Y := by
  obtain ⟨-, -, hW, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
  have hl' : y l ≠ 0 := hl
  refine ⟨(ρ * y l * y l)⁻¹, fun i => z.eta x i l, inv_ne_zero (mul_ne_zero (mul_ne_zero hρ hl') hl'),
    fun i k => ?_⟩
  have hlin : ∀ c : Fin M.h → ℂ_[p], z.G.frm c (fun i => z.eta x i k * y l - z.eta x i l * y k) =
      z.G.frm c (fun i => z.eta x i k) * y l - z.G.frm c (fun i => z.eta x i l) * y k := fun c => by
    simp only [GF.frm, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have h0 := eq_zero_of_forms_eq_zero₂ hEx z (fun i => z.eta x i k * y l - z.eta x i l * y k) (fun j => by
    have e1 : z.G.frm (z.c j) (fun i => z.eta x i k) = _ := hE j k
    have e2 : z.G.frm (z.c j) (fun i => z.eta x i l) = _ := hE j l
    rw [hlin, e1, e2]
    ring) (fun c hc => by rw [hlin, hW c hc k, hW c hc l, zero_mul, zero_mul, sub_zero])
  have h1 : z.eta x i k * y l - z.eta x i l * y k = 0 := congrFun h0 i
  have e3 : z.G.frm (z.c k) (fun i => z.eta x i l) = _ := hE k l
  rw [e3]
  field_simp
  linear_combination h1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
end
