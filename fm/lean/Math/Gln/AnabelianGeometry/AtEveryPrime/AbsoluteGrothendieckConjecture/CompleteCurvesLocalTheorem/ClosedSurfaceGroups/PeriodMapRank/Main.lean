import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.InvariantCharacter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.IsotropicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.RankOneBlockMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Cof (pow_dvd_iff_toZModPow_eq_zero₃ restrict_mem_weightHom_of_le)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cusp_condition_of_classHypotheses_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : r1_Cus_atEveryPrime p M.up := by
  obtain ⟨⟨g, n, α, β, y, h1, h2⟩, h3⟩ := h.cu X M
  obtain ⟨-, -, -, -, hy, hC, -, hz⟩ := h3 g n α β y h1 h2
  obtain ⟨z⟩ := ((h.ex.2.2.2 X).2.2 M).2.1
  obtain ⟨a, t, H, -, -, hH, -, -, hσ, -⟩ := hz z
  exact ⟨n, fun f => y f, z.up, a, t, H, hH, hy, fun v hv => hC ▸ Submodule.subset_span ⟨v, hv, rfl⟩,
    fun f σ hs => (hσ f σ hs).2.2⟩

theorem r1_has_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) (hS : NoUniversalUnramifiedNormAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hF : M.IsFull) (hz : z.Level)
    {g : ℕ} {a b : Fin g → M.V} (hab : SurfSys p M.V g a b) (ψ0 : Fin M.h → Fin M.h → ℤ_[p])
    (h0 : ∑ i, ∑ l, (if l < i then ψ0 i l * AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => M.ab y i) (fun y => M.ab y l) else 0) = 0) :
    r1_Has_atEveryPrime p M.up ψ0 := by
  intro k
  obtain ⟨k', M', ψ, v, hk, hF', hV, hψ, hv, hinv, hq, hcomm⟩ := heisenberg_exists_invariant_character_with_commutators_atEveryPrime h hS z hF hz hab ψ0 h0 k
  obtain ⟨π, hπ⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.2.1 M' (fun w hw => ((hV w).1 hw).1) hF'
  choose u hu using fun i => X.pr_surjective₅ (v i)
  have huV : ∀ i, u i ∈ M.up.V := fun i => (M.hV _).2 (by rw [hu]; exact (hv i).1)
  have hub : ∀ i, M.up.ab (u i) = - Pi.single i 1 := fun i => by rw [M.hab _ (huV i), hu]; exact (hv i).2
  have hVu : M.up.IsModPowerKernel k' M'.up.V := fun w => by
    rw [M'.hV, hV, ← M.hV]
    exact and_congr_right fun hw => by rw [M.hab w hw]
  refine ⟨k', M'.up, ψ, u, π, hk, cusp_condition_of_classHypotheses_atEveryPrime h M', fun g hg => ?_, hVu, hψ, fun i => ⟨huV i, hub i⟩, fun g hg w hw => ?_,
    fun i => ?_, fun i l hl => ?_, fun w hw => ?_⟩
  · obtain ⟨y, hy⟩ := (h.pair.2 X M').1 (X.pr g) hF' fun w => by
      obtain ⟨w, rfl⟩ := X.pr_surjective₅ w
      rw [← map_inv, ← map_mul, ← map_mul, ← M'.hV, ← M'.hV]
      exact r1_conj_mem_atEveryPrime hVu hg w
    refine ⟨y.q, fun w hw => ?_⟩
    rw [M'.hab _ hw, M'.hab _ ((r1_conj_mem_atEveryPrime hVu hg w).1 hw), map_mul, map_mul, map_inv,
      ← hy.2 _ ((M'.hV _).1 hw)]
    exact y.hq _ ((M'.hV _).1 hw)
  · rw [M'.hab _ hw, M'.hab _ ((r1_conj_mem_atEveryPrime hVu hg w).1 hw), map_mul, map_mul, map_inv]
    exact hinv _ ((M.hV _).1 hg) _ ((M'.hV _).1 hw)
  · rw [M'.hab _ ((hVu _).2 ⟨pow_mem (huV i) _, fun j => by
      rw [r1_ab_pow_atEveryPrime M.up (huV i), Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
      exact dvd_mul_right _ _⟩), map_pow, hu]
    exact hq i
  · rw [M'.hab _ ((hVu _).2 ⟨mul_mem (mul_mem (mul_mem (huV i) (huV l)) (inv_mem (huV i))) (inv_mem (huV l)),
      fun j => by rw [r1_ab_comm_atEveryPrime M.up (huV i) (huV l)]; exact dvd_zero _⟩)]
    simp only [map_mul, map_inv, hu]
    exact hcomm i l hl
  · rw [M.hab _ ((hVu w).1 hw).1, M'.hab _ hw]
    exact hπ _ ((M'.hV _).1 hw)

variable (p) in
theorem r1_R1_atEveryPrime : R1_Of_atEveryPrime p := by
  intro h hS X M z hF hz x hx
  obtain ⟨g, a, b, hab⟩ := r1_surf_atEveryPrime h.cu M
  have hx' : z.up.RepresentsMarkedClass₂ x := lt_of_lt_of_le hx (Nat.sub_le _ _)
  have hη : z.up.eta x ≠ 0 := hz x hx
  obtain ⟨ρ, y, hρ, hy, hE⟩ := r1_E_form_atEveryPrime ⟨h.uex, h.upper_classesOfPoint, h.gr, h.uu, h.kernelClassesInvariant₂, h.b0⟩ z.up x hx' hη
    (fun i l => AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => M.ab y i) fun y => M.ab y l) (fun i l => by
      simp only [AbsoluteGrothendieck.SecondMomentModules.om, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring)
    (r1_iso_atEveryPrime h.ex z hab) fun ψ0 h0 => r1_has_atEveryPrime h hS z hF hz hab ψ0 h0
  exact ⟨r1_form_of_atEveryPrime h.uex h.upper_classesOfPoint z.up x hx' ρ y hρ hy hE, r1_rank_atEveryPrime (AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p) h.upper_classesOfPoint z.up x hx' hη⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
