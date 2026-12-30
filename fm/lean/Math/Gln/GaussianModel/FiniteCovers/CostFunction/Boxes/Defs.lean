import Gln.GaussianModel.FiniteCovers.CostFunction.LowCostFlags

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

def zone (R : ℝ) : Set Z := {z | z ∈ T.H ∧ |Z.pos z| ≤ R}

structure Imitates (x R : ℝ) (F : Z → L.SubspaceFlag) (Y : T.B.BandFlag) : Prop where
  harmless {g : Nat.Primes → P.Gates} : (∀ p ∈ T.primes x, Fine 2 x (g p).1) →
    (∀ p ∈ T.primes x, ∀ z, T.B.ψ z ≠ 0 → ∀ y ∈ T.zone R, (∃ π : GaussianInt, p * T.χ z = T.χ y * π) → d2 ((g p).1 z • F y) (F y) ≤ x⁻¹ ^ 1000) →
      T.flagDefectAtScaleLeak x g Y ≤ x⁻¹
  moves_le {g : P.Gates} {η : ℝ} : 0 ≤ η → (∀ z, T.B.ψ z ≠ 0 → ∀ y ∈ T.zone R, d2 (g.1 z • F y) (F y) ≤ η ^ 4) → moves g Y ≤ x ^ 3 * η

end FiniteCoverTheory.Cost.Target
