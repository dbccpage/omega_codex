import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.MarkedChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSurjective
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PlaneData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

structure dc_Dat_atEveryPrime (M : ModAtEveryPrime X) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) where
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
  hφ : Dm *ᵥ basisBoundaryValueAtEveryPrime M = bd u0
  inv : ∀ t, integralInversionRingHom (u0 t : padicIntMvPowerSeries p M.h) = u0⁻¹ t

theorem nonempty_markedChainData_atEveryPrime (M : ModAtEveryPrime X) {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hm : MarkSys p α β y) :
    Nonempty (dc_Dat_atEveryPrime M α β y) := by
  obtain ⟨ψ, h1, h2, h3, -, N, e, Φ, h4, h5⟩ := exists_foxMatrix_generators_splitting_atEveryPrime (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hm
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
    have := sum_foxDerivative_mul_basisBoundaryValue_atEveryPrime M (Sum.elim α (Sum.elim β y) t)
    rw [← h1] at this
    exact this
  · rw [Pi.inv_apply]
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [Function.comp_apply, h1, integralInversion_th, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_add, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]
variable {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem planeForm_leibniz_atEveryPrime (hA : DualityThetaCompatibilityAtEveryPrime p) (s : SrcAtEveryPrime z) (ho : s.OnP) {g n : ℕ} {α β : Fin g → M.V}
    {y : Fin n → M.V} (hM : MarkSys p α β y) (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (Q : dc_Dat_atEveryPrime M α β y)
    (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC)
    (hj : s.onP = j) (θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (hθ : θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)))
    (r0 : Fin M.R) (h0 : θ (basisBoundaryValueAtEveryPrime M r0) ≠ 0) (B : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC))
    (hB : B = (formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map θ) (v v' : Fin M.R → IteratedPowerSeries s.G.CC) (hv : v ⬝ᵥ (θ ∘ basisBoundaryValueAtEveryPrime M) = 0)
    (hv' : v' ⬝ᵥ (θ ∘ basisBoundaryValueAtEveryPrime M) = 0) :
    PlaneEulerOperator (bP B v v') + bP B v v' = bP B (ThP s.T v) v' + bP B v (ThP s.T v') := by
  have hT : ∀ w, ThP s.T w = PlaneEulerOperator ∘ w + M.T.map j *ᵥ w := fun w => by
    rw [Up.ConstantClassPlane.SrcAtEveryPrime.T, hj]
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
  have e := hA X M s.act s.c s.up s.U s.pair s.foxDerivation₂ ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩ t u0 hL g n
    α β y Q.s uA hM hCu Q.hs (fun i => by rw [← huA, Q.hu])
  simp only [← Q.hD] at e
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, hi]
  rw [hP, hP, hP, hT, hT]
  exact leibniz_rule_extends_to_domain (A := IteratedPowerSeries s.G.CC) _ j θ hθ integralInversionRingHom (groupInversionSubst p) io2 hinj hι hi (senDerivation₂ p M.d M.e s.c t)
    (PlaneEulerOperator (K := s.G.CC)) hE (planeEulerOperator_add (K := s.G.CC)) (planeEulerOperator_mul (K := s.G.CC)) (planeInvolution_planeEulerOperator (K := s.G.CC)) uA huA Q.rel Q.hN
    Q.hφ M.T e r0 h0 B hB v v' hv hv'

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
