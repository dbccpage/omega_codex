import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneDuality.MarkedSystemChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.GeneratorDerivativeMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Du Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

structure MarkedSystemChainDataAtEveryPrime (M : ModAtEveryPrime X) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) where
  s : Gen g n → X.F
  u0 : Gen g n → (padicIntMvPowerSeries p M.h)ˣ
  N : Matrix (Fin M.R) (Gen g n) (padicIntMvPowerSeries p M.h)
  Dm : Matrix (Gen g n) (Fin M.R) (padicIntMvPowerSeries p M.h)
  hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F))
  hD : ∀ t r, Dm t r = M.D (s t) r
  hu : ∀ t, (u0 t : padicIntMvPowerSeries p M.h) = th p (M.ab (s t))
  rel : surfaceRelator₄ u0 = 1
  hN : N * Dm = 1
  hρ : rho u0 ᵥ* Dm = 0
  ker : ∀ (A : Type) [CommRing A] (θ : padicIntMvPowerSeries p M.h →+* A) (h : Gen g n → A), h ᵥ* Dm.map θ = 0 →
    ∃ f : A, h = f • (θ ∘ rho u0)
  hφ : Dm *ᵥ basisAugmentationAtEveryPrime M = bd u0
  inv : ∀ t, integralInversionRingHom (u0 t : padicIntMvPowerSeries p M.h) = u0⁻¹ t

theorem nonempty_markedSystemChainData_atEveryPrime (M : ModAtEveryPrime X) {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hm : MarkSys p α β y) :
    Nonempty (MarkedSystemChainDataAtEveryPrime M α β y) := by
  obtain ⟨ψ, h1, h2, h3, -, N, e, Φ, h4, h5⟩ := exists_left_inverse_generator_derivatives_atEveryPrime (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hm
  refine ⟨⟨fun t => (Sum.elim α (Sum.elim β y) t : M.V), ψ ∘ Sum.elim α (Sum.elim β y),
    Matrix.of N, Matrix.of fun t r => M.D (Sum.elim α (Sum.elim β y) t : M.V) r, ?_, fun _ _ => rfl,
    fun t => h1 _, h2, ?_, ?_, fun A _ θ h hh => ?_, ?_, fun t => ?_⟩⟩
  · funext t
    rcases t with t | t | t <;> rfl
  · ext1 r' r
    rw [mul_apply, one_apply]
    exact h4 r' r
  · funext r
    exact (dotProduct_comm _ _).trans (h3 r)
  · obtain ⟨f, hf⟩ := (baseChange_surjective_and_ker_eq_line θ _ _ N e Φ h4 h5).2 h fun r => congrFun hh r
    exact ⟨f, funext hf⟩
  · funext t
    have := fox_fundamental_formula_atEveryPrime M (Sum.elim α (Sum.elim β y) t)
    rw [← h1] at this
    exact this
  · rw [Pi.inv_apply]
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [Function.comp_apply, h1, integralInversion_th, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_add, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]
variable {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem bP_leibniz_ThP_on_cycles_atEveryPrime (hA : DualityThetaCompatibilityAtEveryPrime p) (s : SrcAtEveryPrime z) (ho : s.OnP) {g n : ℕ} {α β : Fin g → M.V}
    {y : Fin n → M.V} (hM : MarkSys p α β y) (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (Q : MarkedSystemChainDataAtEveryPrime M α β y)
    (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC)
    (hj : s.onP = j) (θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (hθ : θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)))
    (r0 : Fin M.R) (h0 : θ (basisAugmentationAtEveryPrime M r0) ≠ 0) (B : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC))
    (hB : B = (formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map θ) (v v' : Fin M.R → IteratedPowerSeries s.G.CC) (hv : v ⬝ᵥ (θ ∘ basisAugmentationAtEveryPrime M) = 0)
    (hv' : v' ⬝ᵥ (θ ∘ basisAugmentationAtEveryPrime M) = 0) :
    PlaneEulerOperator (bP B v v') + bP B v v' = bP B (ThP s.T v) v' + bP B v (ThP s.T v') := by
  have hT : ∀ w, ThP s.T w = PlaneEulerOperator ∘ w + M.T.map j *ᵥ w := fun w => by
    rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.T, hj]
    rfl
  have hP : ∀ w w', bP B w w' = w ⬝ᵥ (B *ᵥ (io2 ∘ w')) := fun _ _ => rfl
  have hinj : Function.Injective (io2 (K := s.G.CC)) := Function.LeftInverse.injective (g := io2) planeInvolution_planeInvolution
  obtain ⟨t, u0, hL⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.O.exists_logarithmIdentity_solution s.ht
  have hE : ∀ f, j (senDerivation₂ p M.d M.e s.c t f) = PlaneEulerOperator (j f) := by
    rw [← hj]
    exact ho.2.2.2.2.1 t u0 hL
  have hi : ∀ f, j (groupInversionSubst p f) = io2 (j f) := by
    rw [← hj]
    exact ho.2.2.2.1
  obtain ⟨uA, huA⟩ : ∃ uA : Gen g n → (padicComplexPowerSeries p M.h)ˣ,
      ∀ t, MvPowerSeries.map (GaussFieldAbelConverse.zc p) (Q.u0 t : padicIntMvPowerSeries p M.h) = uA t :=
    ⟨fun t => Units.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p) : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h).toMonoidHom (Q.u0 t),
      fun _ => rfl⟩
  have e := hA X M s.act s.c s.up s.U s.pair s.fox
    ⟨s.ht, s.H0, s.H1, s.n1, s.c', ⟨s.gal.1, s.gal.2.1, s.gal.2.2.1, s.gal.2.2.2.1, trivial⟩, s.sen⟩ t u0 hL g n
    α β y Q.s uA hM hCu Q.hs (fun i => by rw [← huA, Q.hu])
  simp only [← Q.hD] at e
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, hi]
  rw [hP, hP, hP, hT, hT]
  exact leibniz_rule_extends_to_domain (A := IteratedPowerSeries s.G.CC) _ j θ hθ integralInversionRingHom (groupInversionSubst p) io2 hinj hι hi (senDerivation₂ p M.d M.e s.c t)
    (PlaneEulerOperator (K := s.G.CC)) hE (planeEulerOperator_add (K := s.G.CC)) (planeEulerOperator_mul (K := s.G.CC)) (planeInvolution_planeEulerOperator (K := s.G.CC)) uA huA Q.rel Q.hN
    Q.hφ M.T e r0 h0 B hB v v' hv hv'

theorem exists_phi_ne_zero_on_plane_atEveryPrime (s : SrcAtEveryPrime z) {H : Subgroup s.Γ} (b : s.IsPlaneBase H) (θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC)
    (hth : ∀ a, θ (th p a) = ex (s.β a) (s.γ a)) : ∃ r, θ (basisAugmentationAtEveryPrime M r) ≠ 0 := by
  by_contra hc
  push Not at hc
  let i : Fin M.h := ⟨0, by unfold ModAtEveryPrime.h; omega⟩
  obtain ⟨v, hv, hvi⟩ := s.pair.2.2.2.1 (Pi.single i 1)
  have e := congrArg θ (fox_fundamental_formula_atEveryPrime M ⟨v, hv⟩)
  simp only [map_sum, map_mul θ, hc, mul_zero, Finset.sum_const_zero, hvi] at e
  rw [map_sub, map_one, hth, eq_comm, sub_eq_zero] at e
  have e2 := co_ex (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) 1 0
  rw [e] at e2
  have e3 : s.β (Pi.single i 1) = 0 := by
    simpa [co, PowerSeries.coeff_one] using e2.symm
  obtain ⟨c, hc, hl⟩ := b.β_low
  have e4 := hl (Pi.single i 1)
  rw [e3, norm_zero] at e4
  refine absurd e4 (not_le.2 (mul_pos hc (norm_pos_iff.2 fun h => ?_)))
  simpa using congrFun h i

theorem io2_onP_lg_eq_neg_atEveryPrime (s : SrcAtEveryPrime z) (ho : s.OnP) :
    io2 (s.onP (OpenSubgroupModule.lg p M.lam)) = -s.onP (OpenSubgroupModule.lg p M.lam) := by
  obtain ⟨j, hj, -⟩ := ho.1
  rw [← ho.2.2.2.1, ← hj, ← hj, ← map_neg, ← inversionHom_apply_eq_invA, OpenSubgroupModule.lg, map_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, W71.Du.invA_C, W71.Du.invA_log, mul_neg]

theorem bP_ThP_Tc_eq_bP_ThP_T_atEveryPrime (s : SrcAtEveryPrime z) (ho : s.OnP) (B : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC))
    (v v' : Fin M.R → IteratedPowerSeries s.G.CC) :
    bP B (ThP s.CorrectedPlaneSenMatrix v) v' + bP B v (ThP s.CorrectedPlaneSenMatrix v') = bP B (ThP s.T v) v' + bP B v (ThP s.T v') := by
  have hT : ∀ w, ThP s.CorrectedPlaneSenMatrix w = ThP s.T w + s.onP (OpenSubgroupModule.lg p M.lam) • w := fun w => funext fun i => by
    simp only [ThP, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, add_mulVec, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_assoc]
  have e : (fun r => io2 ((ThP s.T v' + s.onP (OpenSubgroupModule.lg p M.lam) • v') r)) =
      (fun r => io2 (ThP s.T v' r)) - s.onP (OpenSubgroupModule.lg p M.lam) • fun r => io2 (v' r) := funext fun r => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, io2_onP_lg_eq_neg_atEveryPrime s ho]
    ring
  rw [hT, hT, bP, bP, bP, bP, e, mulVec_sub, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul]
  ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
