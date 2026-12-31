import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GaloisOrbitStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.NondegeneratePairing

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FixedAdjoinField

def AbelJacobiIsMorphism : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, T.IsThetaVariety p k C.g → ∀ (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
    ∃ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π ∧
      ∀ V : C.CurvePlace₂, ∃ y : T.M, π V = ZarhinThetaJacobians.cl T y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf

theorem fix_adjoin {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (σ : Ω ≃ₐ[K] Ω) (hk : ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω c)
    (S : Set Ω) (hS : ∀ a ∈ S, σ a = a) : ∀ a ∈ IntermediateField.adjoin k S, σ a = a := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hk x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end FixedAdjoinField

end PadicSections.G.Mv
