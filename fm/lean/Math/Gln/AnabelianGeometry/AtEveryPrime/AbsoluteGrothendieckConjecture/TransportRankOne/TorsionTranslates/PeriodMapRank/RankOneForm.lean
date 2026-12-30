import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.RankOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.CupProductCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.FormsSpan

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eta_eq_rankOne_form_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC)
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
    simp only [GaussField₂.frm, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have h0 := eq_zero_of_forms_vanish_atEveryPrime hEx z (fun i => z.eta x i k * y l - z.eta x i l * y k) (fun j => by
    have e1 : z.G.frm (z.c j) (fun i => z.eta x i k) = _ := hE j k
    have e2 : z.G.frm (z.c j) (fun i => z.eta x i l) = _ := hE j l
    rw [hlin, e1, e2]
    ring) (fun c hc => by rw [hlin, hW c hc k, hW c hc l, zero_mul, zero_mul, sub_zero])
  have h1 : z.eta x i k * y l - z.eta x i l * y k = 0 := congrFun h0 i
  have e3 : z.G.frm (z.c k) (fun i => z.eta x i l) = _ := hE k l
  rw [e3]
  field_simp
  linear_combination h1

theorem blockMatrix_eq_rank_one_form_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) (hE : GaussFieldAbelConverse.ExtensionStatement) (hEta : GaussFieldAbelConverse.EtaFormProperties)
    (hD : EigenvalueShiftOperatorsExistAtEveryPrime p) (hZ : CupProductMultipleIsCoboundary p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hl : z.Level)
    (x : z.G.CC) (hx : z.Cl x) : ∃ (ρ : z.G.CC) (y : Fin (M.d + 1) → z.G.CC), ρ ≠ 0 ∧ y ≠ 0 ∧
      ∀ j k, z.E x j k = ρ * y j * y k := by
  obtain ⟨-, -, hW, -, L, x0, F, hL, -, hLσ, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  have hle := gaussField_le_of_genOver z.G hL
  have hLE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x) := fun σ => (hLσ (sz_j z.G hle σ)).1 fun a ha => σ.2.2 a ha
  have hε := isCompatibleRootsOfUnity_io_eps_atEveryPrime hEx z.G
  let P : Fin M.h → isometricAutFixing (z.G.ext hL).FF → ℤ_[p] := fun i σ => z.P x (sz_j z.G hle σ) i
  have hP : ∀ i, GaussFieldAbelConverse.Hom L (P i) := sz_P_hom_atEveryPrime hC z x hx hle hLE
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
      simp only [w, P, PtAtEveryPrime.β, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, GaussField₂.zp, RingHom.comp_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ i, gaussLinearCombination (z.G.ext hL) w i * (z.G.ext hL).zp (P i σ) - (σ.1 (z.G.io t * x) - z.G.io t * x) = 0 := by
      refine (congrArg (· - (σ.1 (z.G.io t * x) - z.G.io t * x)) e2).trans ?_
      simp only [map_mul, e0, e1]
      ring
    rw [e3, norm_zero]
    positivity⟩
  obtain ⟨D', θ, E, -, -, hEd, -, -, -, -, -, hfin⟩ :=
    ((logDerivLimitTheoremOfKummerData_thm p _ (z.G.ext hL) _ r κ D M.h P f rf ka w hK hDD hdat).2
      (fun i => GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i)) (fun i j => hlim i j)).2.2.2 h2 (z.m x) hx
      (fun i0 l0 h => cupIsCoboundaryModPow_periodMap_atEveryPrime hEx hC hE hD hZ z hf hl x hx hL hLE i0 l0 h) M.d rfl
  have hEE : ∀ a k, (E a k : z.G.CC) = z.G.io t * z.E x a k := fun a k => by
    have e : (E a k : z.G.CC) = (∑ i, w a i * GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i) k) /
      z.G.θ k := hEd a k
    have hθ : z.G.θ k ≠ 0 := gaussField_variable_ne_zero (z.G.ext hL) k
    have e' : ∀ i, GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D (P i) k = z.eta x i k * z.G.θ k :=
      fun i => (hη' i k).symm
    rw [e, div_eq_iff hθ]
    simp only [e', w, PtAtEveryPrime.E, GaussField₂.frm, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  obtain ⟨ρ, yv, hρ, hc, hy, -⟩ := hfin (by
    by_contra hc
    push Not at hc
    apply hl x hx
    funext i k
    refine congrFun (eq_zero_of_forms_vanish_atEveryPrime hEx z (fun i => z.eta x i k) (fun j => ?_) fun c h => hW c h k) i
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

end AbsoluteGrothendieck.TransportRankOne.Res
