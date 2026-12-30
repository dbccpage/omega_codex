import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs
import Gln.GaussianModel.Ramanujan.Pairing.Class
import Gln.GaussianModel.Ramanujan.Lifting.Defs

namespace ArthurParameters

open RamanujanBound Variety Function
open scoped RealInnerProductSpace

variable {k : Type} [Field k] {P : Variety k} {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] (π : P.Covering Γ) (𝒞 : Colours Ω)
  [𝒞.Invariant Γ] {s N : ℕ}

variable {𝒞} in
structure IsVectorClass (b : P.Point → P.Mod → ℝ) (S : P.Point → P.Mod → 𝒞 → EuclideanSpace ℝ (Fin N)) : Prop where
  isClass (v) : π.IsClass fun x V A => ⟪v, S x V A⟫
  bounded {x} {V : P.Mod} {ι : Type} [Fintype ι] (A : ι → 𝒞) : x ∈ π.Z → V.Over x → Pairwise (Disjoint on A) → ∑ j, ‖S x V (A j)‖ ≤ b x V

def NearFibres (g : Fin s → P.G) (I : P.Point → P.Mod → Γ →₀ ℝ) : Prop :=
  ∃ b, ∀ δ > 0, ∃ W, ∀ {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → 𝒞) (u : ι → EuclideanSpace ℝ (Fin N)), Pairwise (Disjoint on c) →
    (∀ i, ‖u i‖ ≤ 1) → ∀ (x : κ → P.Point) (V : κ → P.Mod) (A : κ → 𝒞) (v : κ → EuclideanSpace ℝ (Fin N)), (∀ j, x j ∈ π.Z ∧ (V j).Over (x j)) →
    ∀ a a' : ℝ, (∀ S, IsVectorClass π b S → |∑ j, ⟪v j, S (x j) (V j) (A j)⟫| ≤ a ∧
      |∑ J : Finset (Fin s), (-1) ^ J.card * ∑ j, ⟪v j, S (x j) ((V j).twist (∑ i ∈ J, g i)) (A j)⟫| ≤ a') →
    |∑ j, ∑ i, Lift.overlap (A j) (I (x j) (V j)) (c i) * ⟪v j, u i⟫| ≤ δ * a + W * a'

end ArthurParameters
