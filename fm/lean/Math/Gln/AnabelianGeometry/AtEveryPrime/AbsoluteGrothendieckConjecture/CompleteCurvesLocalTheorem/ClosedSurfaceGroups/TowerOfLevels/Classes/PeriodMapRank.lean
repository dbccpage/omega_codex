import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PeriodMapRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PeriodMapHomomorphism

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.S0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_linearIndependent_periods₂_atEveryPrime (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hl : z.Level)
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
  have hβ : z.β a ≠ 0 := fun h => ha (sz_beta_inj_atEveryPrime hC z (h.trans (by simp [PtAtEveryPrime.β, form])))
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ha
  funext i k
  have h5 : z.β a * z.eta x i k = z.G.zp (a i) * ∑ j, z.G.θ j * z.E x j k := by
    simp only [PtAtEveryPrime.β, PtAtEveryPrime.E, GF.frm, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have := key i l k
    simp only [GF.zp, RingHom.comp_apply] at this ⊢
    linear_combination (-(z.G.θ j * z.G.io (z.c j l))) * this
  rw [hEu k, mul_zero] at h5
  exact (mul_eq_zero.1 h5).resolve_left hβ

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Res

end
