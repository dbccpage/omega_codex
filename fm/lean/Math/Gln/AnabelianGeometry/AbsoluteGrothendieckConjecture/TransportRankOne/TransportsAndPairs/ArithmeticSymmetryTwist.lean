import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.InertiaConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.RingMap

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def inertiaConjHom (σ : padicAbsGaloisGroup p) : padicInertiaSubgroup p →* padicInertiaSubgroup p where
  toFun τ := ⟨σ * τ * σ⁻¹, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport.ps_H_conj p σ τ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    show σ * ((a : padicAbsGaloisGroup p) * b) * σ⁻¹ = (σ * a * σ⁻¹) * (σ * b * σ⁻¹)
    group)

theorem continuous_kH (σ : padicAbsGaloisGroup p) : Continuous (inertiaConjHom p σ) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

variable {p}

theorem mem_G1_of_mem_H0₂ {X : Ctx p} (A : Arith X) (τ : X.H0) : ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ A.G1 :=
  (A.mem τ).1 τ.2

theorem inertiaConjHom_mem {X : Ctx p} (A : Arith X) (σ : A.G1) (τ : X.H0) : inertiaConjHom p (σ : padicAbsGaloisGroup p) τ ∈ X.H0 :=
  (A.mem _).2 (A.G1.mul_mem (A.G1.mul_mem σ.2 (mem_G1_of_mem_H0₂ A τ)) (A.G1.inv_mem σ.2))

theorem rho_eq_rho1_restrict₃ {X : Ctx p} (A : Arith X) (τ : X.H0) : X.ρ τ = A.ρ1 ⟨τ, mem_G1_of_mem_H0₂ A τ⟩ :=
  (A.res τ ⟨_, mem_G1_of_mem_H0₂ A τ⟩ rfl).symm

theorem rho_inertiaConjHom {X : Ctx p} (A : Arith X) (σ : A.G1) (τ : X.H0) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem A σ τ⟩ = A.ρ1 σ * X.ρ τ * (A.ρ1 σ)⁻¹ := by
  let t1 : A.G1 := ⟨τ, mem_G1_of_mem_H0₂ A τ⟩
  let k1 : X.H0 := ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem A σ τ⟩
  have e : ((σ * t1 * σ⁻¹ : A.G1) : padicAbsGaloisGroup p) = ((k1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    simp [t1, k1, inertiaConjHom]
  have h1 : A.ρ1 (σ * t1 * σ⁻¹) = X.ρ k1 := A.res k1 (σ * t1 * σ⁻¹) e
  have h2 : X.ρ τ = A.ρ1 t1 := rho_eq_rho1_restrict₃ A τ
  show X.ρ k1 = _
  rw [← h1, h2, map_mul, map_mul, map_inv]

theorem rho1_inv_apply_apply₂ {X : Ctx p} (A : Arith X) (σ : A.G1) (w : X.F) : A.ρ1 σ⁻¹ (A.ρ1 σ w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem rho1_apply_inv_apply₂ {X : Ctx p} (A : Arith X) (σ : A.G1) (w : X.F) : A.ρ1 σ (A.ρ1 σ⁻¹ w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem rho_inertiaConjHom_twisted_conj {X : Ctx p} (A : Arith X) (σ : A.G1) (v : X.F) (τ : X.H0) (w : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      v * A.ρ1 σ (conjugationCoboundary p X (A.ρ1 σ⁻¹ v) τ * X.ρ τ w * (conjugationCoboundary p X (A.ρ1 σ⁻¹ v) τ)⁻¹) * v⁻¹ := by
  obtain ⟨v', rfl⟩ : ∃ v', v = A.ρ1 σ v' := ⟨A.ρ1 σ⁻¹ v, (rho1_apply_inv_apply₂ A σ v).symm⟩
  rw [rho_inertiaConjHom, conjugationCoboundary_of_mem p X _ τ.2, Subtype.coe_eta, rho1_inv_apply_apply₂]
  simp only [MulAut.mul_apply, MulAut.inv_apply, map_mul, map_inv, MulEquiv.symm_apply_apply]
  group

theorem twistedConj_left_inv₃ {X : Ctx p} (A : Arith X) (σ : A.G1) (v w : X.F) :
    A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ (v * A.ρ1 σ w * v⁻¹) * (A.ρ1 σ⁻¹ v⁻¹)⁻¹ = w := by
  rw [map_mul, map_mul, rho1_inv_apply_apply₂, map_inv (A.ρ1 σ⁻¹) v]
  group

theorem twistedConj_right_inv₃ {X : Ctx p} (A : Arith X) (σ : A.G1) (v w : X.F) :
    v * A.ρ1 σ (A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ w * (A.ρ1 σ⁻¹ v⁻¹)⁻¹) * v⁻¹ = w := by
  rw [map_mul, map_mul, map_inv (A.ρ1 σ) (A.ρ1 σ⁻¹ v⁻¹)]
  simp only [rho1_apply_inv_apply₂]
  group

end
end AbsoluteGrothendieck.TransportRankOne.Pair
