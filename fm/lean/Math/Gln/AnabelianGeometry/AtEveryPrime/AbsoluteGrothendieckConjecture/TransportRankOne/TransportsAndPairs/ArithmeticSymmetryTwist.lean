import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetryTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationForms

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem mem_G1_of_mem_H0₂_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (τ : X.H0) : ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ A.G1 :=
  (A.mem τ).1 τ.2

theorem inertiaConjHom_mem_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (τ : X.H0) : inertiaConjHom p (σ : padicAbsGaloisGroup p) τ ∈ X.H0 :=
  (A.mem _).2 (A.G1.mul_mem (A.G1.mul_mem σ.2 (mem_G1_of_mem_H0₂_atEveryPrime A τ)) (A.G1.inv_mem σ.2))

theorem rho_eq_rho1_restrict₃_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (τ : X.H0) : X.ρ τ = A.ρ1 ⟨τ, mem_G1_of_mem_H0₂_atEveryPrime A τ⟩ :=
  (A.res τ ⟨_, mem_G1_of_mem_H0₂_atEveryPrime A τ⟩ rfl).symm

theorem rho_inertiaConjHom_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (τ : X.H0) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩ = A.ρ1 σ * X.ρ τ * (A.ρ1 σ)⁻¹ := by
  let t1 : A.G1 := ⟨τ, mem_G1_of_mem_H0₂_atEveryPrime A τ⟩
  let k1 : X.H0 := ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩
  have e : ((σ * t1 * σ⁻¹ : A.G1) : padicAbsGaloisGroup p) = ((k1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    simp [t1, k1, inertiaConjHom]
  have h1 : A.ρ1 (σ * t1 * σ⁻¹) = X.ρ k1 := A.res k1 (σ * t1 * σ⁻¹) e
  have h2 : X.ρ τ = A.ρ1 t1 := rho_eq_rho1_restrict₃_atEveryPrime A τ
  show X.ρ k1 = _
  rw [← h1, h2, map_mul, map_mul, map_inv]

theorem rho1_inv_apply_apply₂_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (w : X.F) : A.ρ1 σ⁻¹ (A.ρ1 σ w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem rho1_apply_inv_apply₂_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (w : X.F) : A.ρ1 σ (A.ρ1 σ⁻¹ w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem rho_inertiaConjHom_twisted_conj_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (τ : X.H0) (w : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      v * A.ρ1 σ (conjugationCoboundaryAtEveryPrime p X (A.ρ1 σ⁻¹ v) τ * X.ρ τ w * (conjugationCoboundaryAtEveryPrime p X (A.ρ1 σ⁻¹ v) τ)⁻¹) * v⁻¹ := by
  obtain ⟨v', rfl⟩ : ∃ v', v = A.ρ1 σ v' := ⟨A.ρ1 σ⁻¹ v, (rho1_apply_inv_apply₂_atEveryPrime A σ v).symm⟩
  rw [rho_inertiaConjHom_atEveryPrime, conjugationCoboundary_of_mem_atEveryPrime p X _ τ.2, Subtype.coe_eta, rho1_inv_apply_apply₂_atEveryPrime]
  simp only [MulAut.mul_apply, MulAut.inv_apply, map_mul, map_inv, MulEquiv.symm_apply_apply]
  group

theorem twistedConj_left_inv₃_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v w : X.F) :
    A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ (v * A.ρ1 σ w * v⁻¹) * (A.ρ1 σ⁻¹ v⁻¹)⁻¹ = w := by
  rw [map_mul, map_mul, rho1_inv_apply_apply₂_atEveryPrime, map_inv (A.ρ1 σ⁻¹) v]
  group

theorem twistedConj_right_inv₃_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v w : X.F) :
    v * A.ρ1 σ (A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ w * (A.ρ1 σ⁻¹ v⁻¹)⁻¹) * v⁻¹ = w := by
  rw [map_mul, map_mul, map_inv (A.ρ1 σ) (A.ρ1 σ⁻¹ v⁻¹)]
  simp only [rho1_apply_inv_apply₂_atEveryPrime]
  group

end

end AbsoluteGrothendieck.TransportRankOne.Pair
