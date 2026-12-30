import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Preliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.MarkedSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.LeibnizExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogBoundedDerivation

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.W71.Du Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M}

theorem planeEulerOperator_form_leibniz (hA : DualityThetaCompatibility p) (s : Src z) (ho : s.OnP) (Q : markedGeneratorSystem M) (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC)
    (hj : s.onP = j) (θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (hθ : θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)))
    (r0 : Fin M.R) (h0 : θ (basisDifferentialValue M r0) ≠ 0) (B : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC))
    (hB : B = (formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map θ) (v v' : Fin M.R → IteratedPowerSeries s.G.CC) (hv : v ⬝ᵥ (θ ∘ basisDifferentialValue M) = 0)
    (hv' : v' ⬝ᵥ (θ ∘ basisDifferentialValue M) = 0) :
    PlaneEulerOperator (bP B v v') + bP B v v' = bP B (ThP s.T v) v' + bP B v (ThP s.T v') := by
  have hT : ∀ w, ThP s.T w = PlaneEulerOperator ∘ w + M.T.map j *ᵥ w := fun w => by
    rw [Src.T, hj]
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
  obtain ⟨uA, huA⟩ : ∃ uA : Gen Q.g Q.n → (padicComplexPowerSeries p M.h)ˣ,
      ∀ t, MvPowerSeries.map (GaussFieldAbelConverse.zc p) (Q.u0 t : padicIntMvPowerSeries p M.h) = uA t :=
    ⟨fun t => Units.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p) : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h).toMonoidHom (Q.u0 t),
      fun _ => rfl⟩
  have e := hA X M s.act s.c s.up s.U s.pair s.fox ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩ t u0 hL Q.g Q.n
    Q.α Q.β Q.y Q.s uA Q.mark Q.cusp Q.hs (fun i => by rw [← huA, Q.hu])
  simp only [← Q.hD] at e
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, hi]
  rw [hP, hP, hP, hT, hT]
  exact leibniz_rule_extends_to_domain (A := IteratedPowerSeries s.G.CC) _ j θ hθ integralInversionRingHom (groupInversionSubst p) io2 hinj hι hi (senDerivation₂ p M.d M.e s.c t)
    (PlaneEulerOperator (K := s.G.CC)) hE (planeEulerOperator_add (K := s.G.CC)) (planeEulerOperator_mul (K := s.G.CC)) (planeInvolution_planeEulerOperator (K := s.G.CC)) uA huA Q.rel Q.hN
    Q.hφ M.T e r0 h0 B hB v v' hv hv'

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual
