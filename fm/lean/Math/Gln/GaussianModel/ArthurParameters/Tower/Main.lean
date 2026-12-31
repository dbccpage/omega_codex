import Gln.GaussianModel.ArthurParameters.Tower.NearFibres
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Main
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Pullback

namespace ArthurParameters.Tower

open RamanujanBound Variety RamanujanBound.Lift Average

variable {k : Type} [Field k] [IsAlgClosed k] [Countable k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective]
  [P.Integral] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} [π.Smooth] {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  [𝒞.FiniteEntropy Γ] {𝔽 : Fld p} [IsHard 𝔽.L]

theorem nearFibres' (Λ : π.Laminates 𝒞 𝔽) {B : P.Params} [B.Good π.I] (R : Roots B) [Symmetric R] (F : P.Frames p π.I) (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular)
    {z : P.Point} (hz : z ∈ π.Z) (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) {w}
    (t : Tends p π.Z (fun n => (F.dual n).G) (·.rootEuler p 0) w) : NearFibres π 𝒞 (fun i => B.deg (B.block (R.e i))) (cross π w z) :=
  nearFibres_of Λ R F lef hB hz lci t (Spectator.main k p)

theorem nearFibres (Λ : π.Lamination 𝒞 𝔽) {B : P.Params} [B.Good π.I] (R : Roots B) [Symmetric R] (F : P.Frames p π.I) (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular)
    {z : P.Point} (hz : z ∈ π.Z) (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) {w}
    (t : Tends p π.Z (fun n => (F.dual n).G) (·.rootEuler p 0) w) : NearFibres π 𝒞 (fun i => B.deg (B.block (R.e i))) (cross π w z) :=
  nearFibres' Λ.toWeakLamination R F lef hB hz lci t

end ArthurParameters.Tower
