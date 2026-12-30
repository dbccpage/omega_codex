import Gln.GaussianModel.AllRanks.Twisted.CommonBasisHypotheses
import Gln.GaussianModel.AllRanks.Twisted.CharacterEquidistribution

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Filter Topology ComplexConjugate

variable {n : ℕ} [HasField n] [NeZero n] {k Ω L : Lin} [Tensor k] [Tensor Ω] [Complete Ω] [World L] {P P' : Type} [MulAction (Addr n) P] [Points (Addr n) P]
  [MulAction (Addr n) P'] [Points (Addr n) P'] {B : Curve Ω (Addr n) P'}

structure Quad.Fits (q : Quad (Addr n)) (l : ℕ) (σ : Addr n → ℝ) (η : ℝ) : Prop where
  test : ∃ φ : Test (Fin n) ℂ, ∀ u, φ u = q.κ (shift u)
  profiles : ∃ ψ ψ' : Profile (Addr n), ⇑ψ - ⇑ψ' = σ ∧ ψ.mass = ψ'.mass
  pos : 0 < l
  order (u) : l * q.β u ≤ η
  integralNormHatLeNoise : √l * ∫ ξ, ‖hat q.κ ξ‖ ≤ η
  mean : ∫ ξ, |l * (hat q.κ ξ * conj (hat q.ν ξ)).re / (2 * q.β.mass) - σ ξ| ≤ η

def HasLang (v : B.Var) (A : Curve k (Addr n) (Addr n)) (j : SitedFieldEmbedding k Ω) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ T ∈ A.frames, T.K 0 = ⊤ → ∃ c, ∀ (q : Quad (Addr n)) l σ, T.width = q.width → q.Fits l σ η → Lang v (T.map j) c q l σ ε

def HasCross {v : B.Var} (H : General v L) (C : Curve L (Addr n) P) (x : P) : Prop :=
  ∃ A, ∀ ε > 0, ∃ η > 0, ∀ (q : Quad (Addr n)) l σ, q.Fits l σ η → ∀ T s, IsModel C x T q.ψ s → T.width = q.width →
    ∀ K, IsCompact K → ∀ R : Set Site, R.Countable → ∀ δ > 0, ∃ Θ : Auto Ω, v.field Θ.1.graph ∧ HasDiv v v.base σ (matrixClass Θ ^ l).graph ε ε ∧
      HasValues H x T q R (cocompact _ ⊔ 𝓟 K) A s δ Θ

end Grand.Twisted
