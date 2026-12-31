import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.CuspSections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace (holomorphicClosureProperties₂ torsionValueProperties holomorphicClosureProperties_of_disc)

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem tr_H_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) : holomorphicClosureProperties₂ z.β := holomorphicClosureProperties_of_disc (W71.discFunctionProperties_holds₃ p) z.G z.β (hCL X M z).2.2.1

theorem tr_V_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) {ψ : AddChar M.B z.G.CC} (hψ : Tors z.β ψ) : torsionValueProperties z.β (val z.β ψ) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (hCL X M z).2.2.1).2.1 ψ hψ
  exact ⟨fun a b => (h1 _ _ a b).1, fun a b => (h1 _ _ a b).2, h2, h3⟩

theorem tr_hol_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (f : padicIntMvPowerSeries p M.h) : Hol z.β (onZ z.G.io z.β f) :=
  ((W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (hCL X M z).2.2.1).2.2.2.2.2.2.2.2.2 _ fun r hr =>
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.map_padicInt_mem_tateAlgebraEqualRadius f ((Real.rpow_nonneg (Nat.cast_nonneg p) _).trans hr.1) hr.2.1).1

theorem tr_val_one_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) {f : PowerSeries z.G.CC} (hf : Hol z.β f) :
    val z.β 1 f = PowerSeries.constantCoeff f :=
  (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (hCL X M z).2.2.1).2.2.2.2.1 f hf

theorem tr_inj_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) {a : M.B} (ha : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h⟩ := (hCL X M z).2.1
  have := h a
  rw [ha, norm_zero] at this
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hc)

theorem tr_pt_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) : tr_St z.T z.C ∧
    (∃ B, (1 - z.T) * z.T = (PowerSeries.X : PowerSeries z.G.CC) • B) ∧
    (∀ (x : z.G.CC) (v : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC), (∀ r, Hol z.β (v r)) → dd z.β M.δ v = 0 →
      tr_Th z.T v - (1 + PowerSeries.C x * PowerSeries.X : PowerSeries z.G.CC) • v ∈ z.C →
      ∃ v0 ∈ z.K x, v - v0 ∈ z.C) ∧
    ∀ ψ, Tors z.β ψ → ∀ u ∈ z.C, (∀ r, Hol z.β (u r)) → (fun r => val z.β ψ (u r)) ∈ z.Cv ψ := by
  obtain ⟨⟨g, n, α, β, y, h1, h2⟩, h3⟩ := hCu X M
  obtain ⟨a, t, H, xc, w, -, -, hw, -, hK, -, hC, hv, hx⟩ := (h3 g n α β y h1 h2).2.2.2.2.2.2.2 z
  obtain ⟨⟨_, _, _, hB, -⟩, -, -, -, -, -, hK', -⟩ := hCL X M z
  obtain ⟨B, -, hB⟩ := hB.1.2.1
  have hS : tr_St z.T z.C := hC ▸ tr_St_span w xc fun f => (((hK' _).2.1 _).1 (hK f).1).1.2
  refine ⟨hS, ⟨B, hB⟩, fun x v g1 g2 g3 => ?_, fun ψ hψ u hu g1 => ?_⟩
  · obtain ⟨v0, g4, c, hc, g5⟩ := (hx x).2.2.2.2 v g1 g2 ⟨1, one_ne_zero, by rw [one_smul]; exact g3⟩
    exact ⟨v0, g4, tr_rep hS hB (((hK' _).2.1 _).1 g4).1.2 g3 hc g5⟩
  · have hh : ∀ f r, Hol z.β (w f r) := fun f r => by rw [hw]; exact tr_hol_atEveryPrime z hCL _
    rw [(hv ψ hψ).1]
    rw [hC] at hu
    by_cases e : ψ = 1
    · subst e
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => PowerSeries.constantCoeff (b f), funext fun r => ?_⟩
      rw [tr_val_one_atEveryPrime z hCL (g1 r)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, tr_val_one_atEveryPrime z hCL (hh _ _)]
    · exact tr_val_span (tr_H_atEveryPrime z hCL) (tr_V_atEveryPrime z hCL hψ) hh ((hv ψ hψ).2 e) g1 hu

end

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)

theorem tr_beta_atEveryPrime (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [ClosedSurfaceClasses.L0.PtAtEveryPrime.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tr_chi_norm_atEveryPrime : ‖z1.G.io (chi p t.y.σ)‖ = 1 := by
  rw [z1.G.io_norm, chi, ← rankOneBaseCp_iota_eq₂, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm, PadicInt.norm_units]

theorem tr_chi_ne_atEveryPrime : z1.G.io (chi p t.y.σ) ≠ 0 := fun e => by
  have := tr_chi_norm_atEveryPrime t
  rw [e, norm_zero] at this
  exact zero_ne_one this

abbrev tr_Γ_atEveryPrime : PowerSeries z.G.CC →+* PowerSeries z1.G.CC :=
  mapRescaleRingHom (t.γ : z.G.CC →+* z1.G.CC) (z1.G.io (chi p t.y.σ))

theorem tr_th_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (a : M.B) : onZ z.G.io z.β (th p a) = es (z.β a) :=
  (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (hCL X M z).2.2.1).2.2.2.2.2.2.2.2.1 a

theorem tr_j_psh_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (f : padicComplexPowerSeries p M.h) :
    tr_j z1.G.io z1.β (SenEquivariantTransport.semilinearPushforwardRingHom t.y.σ (latticeMapMatrix₂ p t.y.q) f) = tr_Γ_atEveryPrime t (tr_j z.G.io z.β f) := by
  rw [SenEquivariantTransport.semilinearPushforwardRingHom_apply, tr_j_apply z.G.io]
  exact onS_pshC (io := z.G.io) (t.γ : z.G.CC →+* z1.G.CC) _ t.y.σ t.y.q t.mapEmbeddingEqSmul (tr_beta_atEveryPrime t) _
    (tr_j_apply _ _) (tr_th_atEveryPrime hCL z1) f

theorem tr_k_psh_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (f : padicIntMvPowerSeries p M.h) :
    tr_k z1.G.io z1.β (binomialSubstRingHom (latticeMapMatrix₂ p t.y.q) f) = tr_Γ_atEveryPrime t (tr_k z.G.io z.β f) := by
  rw [← psh_eq]
  exact (congrArg (tr_j z1.G.io z1.β) (tr_P_map t.y.σ _ f).symm).trans (tr_j_psh_atEveryPrime t hCL _)

theorem tr_k_th_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (a : M.B) : tr_k z.G.io z.β (th p a - 1) = es (z.β a) - 1 := by
  rw [map_sub, map_one, tr_k_eq, tr_th_atEveryPrime hCL]

theorem tr_tors_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {ψ : AddChar M.B z.G.CC} (h : ∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) :
    Tors z.β ψ := ⟨h, fun a ha => by rw [tr_inj_atEveryPrime z hCL ha, AddChar.map_zero_eq_one]⟩

theorem tr_del_ne_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) : ∃ r, es (z.β (M.δ r)) - 1 ≠ 0 := by
  obtain ⟨_, w, i0, -, -, h, -⟩ := (hCL X M z).1
  by_contra hn
  push Not at hn
  simp only [dd, hn, mul_zero, Finset.sum_const_zero] at h
  exact PowerSeries.X_ne_zero h.symm

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
