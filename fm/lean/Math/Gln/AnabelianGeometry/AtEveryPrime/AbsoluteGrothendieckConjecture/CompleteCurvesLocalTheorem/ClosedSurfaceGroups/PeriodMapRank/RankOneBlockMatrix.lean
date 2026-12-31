import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.RankOneBlockMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SpanningForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CupProductModuloPrimePower

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Res (isCompatibleRootsOfUnity_io_eps_atEveryPrime toZModPow_eq_iff_pow_dvd_sub coboundary_modPow_of_pow_mul_coboundary)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_E_form_atEveryPrime (h : r1_In_atEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.RepresentsMarkedClass₂ x) (hl : z.eta x ≠ 0)
    (Ω : Fin M.h → Fin M.h → ℤ_[p]) (hΩ : ∀ i l, Ω l i = - Ω i l)
    (hiso : ∀ a b, ∑ i, ∑ l, z.c a i * z.c b l * GaussFieldAbelConverse.zc p (Ω i l) = 0)
    (hH0 : ∀ ψ : Fin M.h → Fin M.h → ℤ_[p], ∑ i, ∑ l, (if l < i then ψ i l * Ω i l else 0) = 0 → r1_Has_atEveryPrime p M ψ) :
    ∃ (ρ : z.G.CC) (y : Fin (M.d + 1) → z.G.CC), ρ ≠ 0 ∧ y ≠ 0 ∧ ∀ j k, z.E x j k = ρ * y j * y k := by
  have hEx := h.ex
  have hC := h.cl
  have hH := AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p
  have hEta := GaussFieldAbelConverse.etaFormProperties_holds₂
  obtain ⟨-, -, hW, -, L, x0, F, hL, -, hLσ, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  have hle := gaussField_le_of_genOver z.G hL
  have hLE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x) := fun σ => (hLσ (sz_j z.G hle σ)).1 fun a ha => σ.2.2 a ha
  have hε := isCompatibleRootsOfUnity_io_eps_atEveryPrime (AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p) z.G
  let P : Fin M.h → isometricAutFixing (z.G.ext hL).FF → ℤ_[p] := fun i σ => z.P x (sz_j z.G hle σ) i
  have hP : ∀ i, GaussFieldAbelConverse.Hom L (P i) := r1_P_hom_atEveryPrime hC z x hx hle hLE
  obtain ⟨⟨D, hDD⟩, hη⟩ := (hH _ M.h z.G).2.2 L x0 F hL
  have hη' := (hη (sz_j z.G hle) (z.P x) (fun _ => rfl) hP).2 D hDD
  obtain ⟨r, κ, hK⟩ := GaussFieldAbelConverse.Ch.exists_isKummerData_of_compatibleRoots (z.G.ext hL) hε
  have hE1 := (hEta p _ (z.G.ext hL) _ r κ D hK hDD).1
  choose f hf' hlim using fun i => (hE1 (P i) (hP i)).1
  choose rf ka hk using hf'
  obtain ⟨t, ht0, ht⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < (‖z.c‖ + 1)⁻¹ by positivity)
  have htne : z.G.io t ≠ 0 := (map_ne_zero z.G.io).2 (norm_pos_iff.1 ht0)
  let w : Fin (M.d + 1) → Fin M.h → z.G.CC := fun a i => z.G.io (t * z.c a i)
  have hdat : isKummerApproxData (z.G.ext hL) _ P f rf ka w := ⟨fun i k => hk i k, fun a i =>
    ⟨(z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩, by
      have h1 : ‖z.c a i‖ ≤ ‖z.c‖ := (norm_le_pi_norm (z.c a) i).trans (norm_le_pi_norm z.c a)
      have h2 : ‖t‖ * (‖z.c‖ + 1) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity), one_div]
        exact ht.le
      show ‖z.G.io (t * z.c a i)‖ ≤ 1
      rw [z.G.io_norm, norm_mul]
      nlinarith [norm_nonneg t]⟩⟩
  have h2 : linearCombinationApproxCoboundary (z.G.ext hL) P w := fun k => ⟨z.G.io t * x, fun σ => by
    have e0 : σ.1 (z.G.io t) = z.G.io t := σ.2.2 _ (hle (gaussField_io_mem z.G t))
    have e1 : σ.1 x = x + z.β (z.P x (sz_j z.G hle σ)) := sz_P_spec_atEveryPrime z x (sz_j z.G hle σ) (hLE σ)
    have e2 : ∑ i, (∑ a, z.G.θ a * w a i) * z.G.zp (P i σ) = z.G.io t * z.β (z.P x (sz_j z.G hle σ)) := by
      simp only [w, P, PtAtEveryPrime.β, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, GF.zp, RingHom.comp_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ i, gaussLinearCombination (z.G.ext hL) w i * (z.G.ext hL).zp (P i σ) - (σ.1 (z.G.io t * x) - z.G.io t * x) = 0 := by
      refine (congrArg (· - (σ.1 (z.G.io t * x) - z.G.io t * x)) e2).trans ?_
      simp only [map_mul, e0, e1]
      ring
    rw [e3, norm_zero]
    positivity⟩
  let la : Fin M.h → Fin (M.d + 1) → z.G.CC := fun i =>
    GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i)
  obtain ⟨-, hMC⟩ := logDerivLimitTheoremOfKummerData_thm p _ (z.G.ext hL) _ r κ D M.h P f rf ka w hK hDD hdat
  obtain ⟨hM1, hM2, hM3, -⟩ := hMC la (fun i j => hlim i j)
  have hmem : ∀ i j, la i j ∈ (z.G.ext hL).FF := fun i j => (hE1 (P i) (hP i)).2.2.1 j
  have hWW : ∀ a b k l : Fin (M.d + 1), weightedLimitMatrix (z.G.ext hL) w la a k * weightedLimitMatrix (z.G.ext hL) w la b l =
      weightedLimitMatrix (z.G.ext hL) w la a l * weightedLimitMatrix (z.G.ext hL) w la b k := fun a b k l => by
    obtain ⟨s, hs⟩ := r1_lin z.G.zp (z.G.io.injective.comp 
      ((injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h => AbsoluteGrothendieck.PointsSpecialisationsForms.Lv.zc_ne_zero_of_ne_zero a h ha)) Ω
      (fun i i' => la i k * la i' l - la i l * la i' k) hΩ (fun i i' => by ring) (fun i => by ring)
      fun ψ hψ => hM3 (z.m x) hx ψ (r1_M3_atEveryPrime h z x hx hl hL hLE ψ (hH0 ψ hψ)) k l
    have e1 : weightedLimitMatrix (z.G.ext hL) w la a k * weightedLimitMatrix (z.G.ext hL) w la b l -
        weightedLimitMatrix (z.G.ext hL) w la a l * weightedLimitMatrix (z.G.ext hL) w la b k =
        s * z.G.io (t * t * ∑ i, ∑ i', z.c a i * z.c b i' * GaussFieldAbelConverse.zc p (Ω i i')) := by
      show (∑ i, w a i * la i k) * (∑ i, w b i * la i l) - (∑ i, w a i * la i l) * (∑ i, w b i * la i k) = _
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      have := hs i i'
      simp only [w, map_mul, GF.zp, RingHom.comp_apply] at this ⊢
      linear_combination (z.G.io t * z.G.io t * z.G.io (z.c a i) * z.G.io (z.c b i')) * this
    rw [hiso, mul_zero, map_zero, mul_zero] at e1
    exact sub_eq_zero.1 e1
  obtain ⟨D', θ, E, -, -, hEd, -, -, -, -, -, hfin⟩ := closedFormVanishingWedge_of_wedges_eq_zero (z.G.ext hL) D hDD w la
    (fun a i => (hdat.2 a i).1) hmem hM1 (hM2 h2) hWW M.d rfl
  have hEE : ∀ a k, (E a k : z.G.CC) = z.G.io t * z.E x a k := fun a k => by
    have e : (E a k : z.G.CC) = (∑ i, w a i * GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i) k) /
      z.G.θ k := hEd a k
    have hθ : z.G.θ k ≠ 0 := gaussField_variable_ne_zero (z.G.ext hL) k
    have e' : ∀ i, GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i) k = z.eta x i k * z.G.θ k :=
      fun i => (hη' i k).symm
    rw [e, div_eq_iff hθ]
    simp only [e', w, PtAtEveryPrime.E, GF.frm, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  obtain ⟨ρ, yv, hρ, hc, hy, -⟩ := hfin (by
    by_contra hc
    push Not at hc
    apply hl
    funext i k
    refine congrFun (r1_span_atEveryPrime hEx z (fun i => z.eta x i k) (fun j => ?_) fun c h => hW c h k) i
    have := hEE j k
    rw [hc j k] at this
    exact (mul_eq_zero.1 this.symm).resolve_left htne)
  refine ⟨(ρ : z.G.CC) / z.G.io t, fun j => (yv j : z.G.CC),
    div_ne_zero (fun h => hρ (Subtype.ext h)) htne,
    fun h => hy (funext fun j => Subtype.ext (congrFun h j)), fun j k => ?_⟩
  have e : z.G.io t * z.E x j k = (ρ : z.G.CC) * (yv j : z.G.CC) * (yv k : z.G.CC) := by
    rw [← hEE, hc j k]
    rfl
  field_simp
  linear_combination e

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
