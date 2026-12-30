import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.FibreCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
variable {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])
  (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ)

def imageCoordinateSubmodule {m : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p]) : Submodule ℂ_[p] (Fin R → ℂ_[p]) :=
  Submodule.map v.equivFun.toLinearMap (LinearMap.range E.mulVecLin)

theorem mem_imageCoordinateSubmodule {m : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p]) (u : Fin R → ℂ_[p]) :
    u ∈ imageCoordinateSubmodule v E ↔ ∃ a, v.equivFun (E.mulVec a) = u := by
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨E.mulVec a, ⟨a, rfl⟩, rfl⟩

theorem equivFun_fib_mulVec (H0 : Subgroup (padicInertiaSubgroup p)) (Tz : Matrix (Fin R) (Fin R) ℂ_[p])
    (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) {m : ℕ}
    (E : Matrix (Fin R) (Fin m) ℂ_[p]) (hTE : Tz * E = 0) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0) (a : Fin m → ℂ_[p]) :
    v.equivFun (fib p U ζ σ (E.mulVec a)) = fun l => σ • v.equivFun (E.mulVec a) l := by
  refine equivFun_fib_of_weight_zero U ζ v w H0 hv σ hσ _ fun l hl => weight_eq_zero_of_mem_ker v w Tz hT _ ?_ l hl
  rw [Matrix.mulVec_mulVec, hTE, Matrix.zero_mulVec]

theorem smul_mem_imageCoordinateSubmodule (H H0 : Subgroup (padicInertiaSubgroup p)) (Tz : Matrix (Fin R) (Fin R) ℂ_[p])
    (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) {m : ℕ}
    (E : Matrix (Fin R) (Fin m) ℂ_[p]) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p]) (hTE : Tz * E = 0)
    (hcol : ∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j) :
    ∀ σ ∈ H ⊓ H0, ∀ u ∈ imageCoordinateSubmodule v E, (fun y => σ • u y) ∈ imageCoordinateSubmodule v E := by
  intro σ hσ u hu
  obtain ⟨a, rfl⟩ := (mem_imageCoordinateSubmodule v E u).1 hu
  rw [← equivFun_fib_mulVec U ζ v w H0 Tz hT hv E hTE σ hσ.2 a, fib_E U ζ σ E (cc σ) (hcol σ hσ.1)]
  exact (mem_imageCoordinateSubmodule v E _).2 ⟨_, rfl⟩

theorem inertia_smul_mulVec₃ {m : ℕ} (σ : padicInertiaSubgroup p) (Ω : Matrix (Fin m) (Fin m) ℂ_[p]) (a : Fin m → ℂ_[p]) :
    (fun j => σ • Ω.mulVec a j) = (Ω.map fun x => σ • x).mulVec fun j => σ • a j := by
  funext j
  exact RingHom.map_mulVec (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) Ω a j

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
