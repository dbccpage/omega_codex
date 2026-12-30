import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConjugationMatrix
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem r1_res_eig (hO : RestrictionToSigmaRingHom p) (hS : TorsionTranslationRingHom p) {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    {d e R : ℕ} (io : ℂ_[p] →+* CC) {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (hHT : openActionHodgeTateData p d e act c up)
    (hL : isLogHodgeTateDecomposition p d e c up t u) (tt : Fin (d + 1) → CC) (β : (Fin (d + 1 + e) → ℤ_[p]) → CC)
    (hβ : beta p io tt c = β) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _)
    (m : Fin R → padicComplexPowerSeries p (d + 1 + e)) (hm : ∀ r, m r ∈ polydiscFunctionSubring p _) (a : Fin (d + 1) → ℂ_[p]) (a0 : Fin e → ℂ_[p])
    (i : Fin R) (H : senDerivation₂ p d e c t (m i) + T.mulVec m i =
      (1 + (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l)) * m i) :
    ThetaConnection (T.map (res p io β ζ)) (fun r => res p io β ζ (m r)) i =
      (1 + PowerSeries.C (∑ j, tt j * io (a j)) * PowerSeries.X) * res p io β ζ (m i) := by
  obtain ⟨o1, o2, o3⟩ := (hO d e c up CC io tt).2.2.2 act t u hHT hL
  rw [hβ] at o1 o2 o3
  obtain ⟨s1, s2⟩ := torsionShift_log_combinations hS hζ hHT hL
  have m1 : ∀ j, MvPowerSeries.C (a j) * t j ∈ polydiscFunctionSubring p _ := fun j => mul_mem (C_mem_polydiscFunctionSubring _) (s1 j).1
  have m2 : ∀ l, MvPowerSeries.C (a0 l) * u l ∈ polydiscFunctionSubring p _ := fun l => mul_mem (C_mem_polydiscFunctionSubring _) (s2 l).1
  have m3 := add_mem (sum_mem (t := Finset.univ) fun j _ => m1 j) (sum_mem (t := Finset.univ) fun l _ => m2 l)
  have hla : res p io β ζ (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) =
      PowerSeries.C (∑ j, tt j * io (a j)) * PowerSeries.X := by
    rw [translateRes_add io β hS hζ (sum_mem fun j _ => m1 j) (sum_mem fun l _ => m2 l), translateRes_sum io β hS hζ _ m1,
      translateRes_sum io β hS hζ _ m2, map_sum, Finset.sum_mul, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e)))
        fun l _ => by rw [translateRes_mul io β hS hζ (C_mem_polydiscFunctionSubring _) (s2 l).1, AbsoluteGrothendieck.TransportRankOne.res.eq_1 p io β ζ (u l), (s2 l).2, o2,
          mul_zero], add_zero]
    exact Finset.sum_congr rfl fun j _ => by
      rw [translateRes_mul io β hS hζ (C_mem_polydiscFunctionSubring _) (s1 j).1, translateRes_C io β hS hζ, AbsoluteGrothendieck.TransportRankOne.res, (s1 j).2, o1, map_mul]
      ring
  have h1 : res p io β ζ 1 = 1 := by simpa using translateRes_C io β hS hζ 1
  have h2 := congrArg (res p io β ζ) H
  have m4 : ∀ l, T i l * m l ∈ polydiscFunctionSubring p _ := fun l => mul_mem (hT i l) (hm l)
  rw [translateRes_mul io β hS hζ (add_mem (one_mem _) m3) (hm i), translateRes_add io β hS hζ (one_mem _) m3, hla, h1,
    Matrix.mulVec, dotProduct, translateRes_add io β hS hζ (sh_E hS hζ hHT hL (hm i)).1 (sum_mem fun l _ => m4 l),
    translateRes_sum io β hS hζ _ m4, AbsoluteGrothendieck.TransportRankOne.res, (sh_E hS hζ hHT hL (hm i)).2, o3] at h2
  rw [← h2]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => (translateRes_mul io β hS hζ (hT i l) (hm l)).symm

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem r1_cusp (hEx : MarkedGroupDataExist₂ p) (hE : r1_Eig_Cut p) {X : Ctx p} {M M' : Mod X} (z : Pt M)
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (ψ : AddChar M'.B ℂ_[p])
    (hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ)) (hC : r1_Cus p M') :
    ∃ (n : ℕ) (y : Fin n → X.F) (x : Fin n → z.G.CC), (∀ f, y f ∈ Rad X.x ∧ x f ∈ z.G.FF) ∧
      M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ) =
        Submodule.span (PowerSeries z.G.CC) (Set.range fun f => r1_w p z π ψ (y f)) ∧
      (∀ f, IsEig (fun a => z.β (π a)) (r1_T p z π ψ) (x f) (r1_w p z π ψ (y f))) ∧
      ∀ f, r1_δ p z π ψ ⬝ᵥ r1_w p z π ψ (y f) = 0 := by
  have hS := AbsoluteGrothendieck.TransportRankOne.torsionTranslationRingHom_main p
  obtain ⟨n, y, z0, a, t, H, hH, hy, hsp, hσ⟩ := hC
  obtain ⟨hspan, act, c, up, U, hP, hF, hB, hc, -⟩ := ((hEx.2.2.2 X).2.2 M').2.2.2.2 z0
  choose μ hμ using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1
    (hspan _ (weight_one_pullbackFormCoords π hle hπ _ (z.c_wt j)))
  have hβ : beta p z.G.io (fun l => ∑ j, z.G.θ j * z.G.io (μ j l)) c = fun a => z.β (π a) := funext fun b => by
    simp only [beta, Pt.β, hc, ← form_pullbackFormCoords, ← hμ, form_lin_c, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  let J := translateRestrictionHom hS z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) hζ
  have hw : ∀ v, r1_w p z π ψ v = fun r => J (M'.D v r) := fun _ => rfl
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := id hB
  obtain ⟨th0, u, hL⟩ := hSen.2.2.2.2.1
  refine ⟨n, y, fun f => ∑ l, (∑ j, z.G.θ j * z.G.io (μ j l)) * z.G.io (a f l), fun f => ⟨hy f, sum_mem fun l _ =>
    mul_mem (sum_mem fun j _ => mul_mem (sz_theta_mem _ _) (gaussField_io_mem _ _)) (gaussField_io_mem _ _)⟩,
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_), fun f => ⟨fun r => ?_, fun i => ?_⟩, fun f => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp v hv)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => J (g f), funext fun r => ?_⟩
    show _ = J (M'.D v r)
    simp [← hg, hw]
  · rintro _ ⟨f, rfl⟩
    exact ⟨y f, hy f, rfl⟩
  · exact r1_hol (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p) hS z π hζ _
  · obtain ⟨a0, h0⟩ := hE (r1_p3 X) _ _ _ act c up U M'.T (isFreeSenModule_of_isFreeSenModuleWith hB) (H ⊓ act.G) (M'.D (y f))
      (fun σ => M'.ab (t f σ)) (a f) (by rw [Subgroup.coe_inf]; exact hH.inter act.G_open)
      (fun σ h => by
        rw [← (hσ f ⟨σ, hP.1 h.2⟩ h.1).1]
        exact (hF.2.2.2.2 ⟨σ, hP.1 h.2⟩ h.2 _ (M'.cap.1 (hy f))).symm)
      (fun σ h j => by rw [hc]; exact (hσ f ⟨σ, hP.1 h.2⟩ h.1).2 j) th0 u hL
    exact r1_res_eig (AbsoluteGrothendieck.W71.restrictionToSigmaRingHom_holds p) hS z.G.io hζ hHT hL _ _ hβ M'.T (fun i j r hr => hSen.2.2.1 r hr i j)
      (fun r => iA p (M'.D (y f) r)) (fun r => (hS _).1 _) (a f) a0 i (h0 i)
  · have h1 := congrArg J (dZ_foxDerivative_eq_th_sub_one₃ M' act c up U ⟨hP, hF, hB⟩ _ (M'.cap.1 (hy f)))
    rw [M'.cap.2 _ (hy f), AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, sub_self, map_zero, dZ, map_sum] at h1
    rw [dotProduct_comm, ← h1]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, map_sub, map_one]; rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
