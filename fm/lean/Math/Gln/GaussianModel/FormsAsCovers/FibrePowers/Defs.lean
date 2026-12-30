import Gln.GaussianModel.FormsAsCovers.FibrePowers.Counting
import Gln.GaussianModel.AllRanks.VarietyProperties.ShtukaCover

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open Grand.Volume (Exact IsUnits)
open Grand.Variety (late)

structure Factor where
  F : Lin
  [tensor : Tensor F]
  [complete : Complete F]
  [products : Products F]
  k : SubField F
  [exact : Exact k]
  φ : Scaling k
  H : Count.Sizes k
  d : ℕ
  𝒯 : Sys F → Prop
  upLow : H.UpLow d 𝒯
  grows : ∃ e, ∀ N, 𝒯 N → N.Over k ⊤ → φ.Grows e N
  stable : Count.Stable φ H late d
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  u : E → ℕ → InvertibleMatrixClass F
  isUnits : IsUnits φ H late u
  cauchy : ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (late.toFilter ×ˢ late.toFilter) (u ψ ·.1) (u ψ ·.2)
  big : ∃ Q, IsPolytope Q ∧ 0 < Volume.vol (isUnits.numbers stable) Q

attribute [instance] Factor.tensor Factor.complete Factor.products Factor.exact Factor.group Factor.module

abbrev Factor.numbers (𝓕 : Factor) : Numbers 𝓕.E 𝓕.d := 𝓕.isUnits.numbers 𝓕.stable

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {J : Type}

structure Compositum (𝓕 : J → Factor) (φ : Flow k) where
  emb (j : J) : SitedFieldEmbedding (𝓕 j).F Ω
  const (j : J) {ι : Type} [Finite ι] {X : (𝓕 j).F.Sub ι} : (𝓕 j).k X → k (emb j X)
  flow (j : J) {ι : Type} [Finite ι] {t : ℝ} : 0 < t → ∀ X : (𝓕 j).F.Sub ι, emb j ((𝓕 j).φ.emb t X) = φ.emb t (emb j X)

namespace Compositum
variable [Fintype J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ)

def prod : (∀ j, Sys (𝓕 j).F) →* Sys Ω := ∏ j, (sysMap (𝓚.emb j)).comp (Pi.evalMonoidHom _ j)

theorem prod_apply (N : ∀ j, Sys (𝓕 j).F) : 𝓚.prod N = ∏ j, sysMap (𝓚.emb j) (N j) := by simp [prod]

def Tiny (δ : ℝ) (X : Sys Ω) : Prop :=
  X.Over k ⊤ ∧ ∃ N : ∀ j, Sys (𝓕 j).F, (∀ j, (N j).Over (𝓕 j).k ⊤ ∧ (𝓕 j).H.tilt (N j) 1 ≤ δ) ∧ Sys.Covers k δ (𝓚.prod N) X

end Compositum

def HasRays [Fintype J] (𝓕 : J → Factor) : Prop :=
  ∀ δ > (0 : ℝ), ∀ s > (0 : ℝ), ∀ s₀ : ℝ, ∃ T > (0 : ℝ), ∃ e : ℕ, ∃ C > (0 : ℝ),
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Flow k} (𝓚 : Compositum 𝓕 φ), k.Rich →
      ∀ N : ∀ j, Sys (𝓕 j).F, (∀ j, (N j).Over (𝓕 j).k ⊤ ∧ (𝓕 j).H.tilt (N j) T ≤ s₀) →
        ∃ μ ≥ (1 : ℝ), ∃ (L : ℕ) (V : ℕ → ∀ j, Sys (𝓕 j).F), (∀ l j, (V l j).Over (𝓕 j).k ⊤) ∧ (∀ l ≥ L, V l = 1) ∧
          (∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (𝓚.prod (V l)).hull k (μ / 2 ^ (e * l))) ∧
          (∀ j, (𝓕 j).H.Size ((∏ l ∈ Finset.range L, V l ^ 2 ^ l) j) s) ∧
          (𝓚.prod (N * ∏ l ∈ Finset.range L, V l ^ 2 ^ l)).hull k (C * μ) ≤ δ * (C * μ)

end FormsAsCovers.Powers
