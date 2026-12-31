import Gln.GaussianModel.AllRanks.CountingFunctions.Statement

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type}

structure Flow (k : SubField Ω) where
  emb : ℝ → SitedFieldEmbedding Ω Ω
  emb_one {ι : Type} [Finite ι] (X : Ω.Sub ι) : emb 1 X = X
  emb_mul {ι : Type} [Finite ι] {s t : ℝ} : 0 < s → 0 < t → ∀ X : Ω.Sub ι, emb (s * t) X = emb s (emb t X)
  emb_mem {ι : Type} [Finite ι] {t : ℝ} {X : Ω.Sub ι} : 0 < t → k X → k (emb t X)

def Flow.flow (φ : Flow k) (t : ℝ) : Sys Ω →* Sys Ω := sysMap (φ.emb t)

def Flow.along (φ : Flow k) (t : ℚ) : (I → Sys Ω) →* I → Sys Ω := (φ.flow t).compLeft I

@[simp] theorem Flow.along_apply (φ : Flow k) (t : ℚ) (N : I → Sys Ω) (n : I) : φ.along t N n = φ.flow t (N n) := rfl

def HasFewFunctionsInMean (k : SubField Ω) (𝒰 : Ultrafilter I) (N : I → Sys Ω) (κ : I → ℝ) (v : ℝ) : Prop := ∀ Λ ≥ 0, hullIn k 𝒰 N κ Λ ≤ v

def Under (k : SubField Ω) (𝒰 : Ultrafilter I) (N M : I → Sys Ω) : Prop := ∀ ε > 0, ∀ᶠ n in 𝒰, Sys.Covers k ε (M n) (N n)

structure Smallness (φ : Flow k) where
  Tiny : ℝ → Sys Ω → Prop
  «over» {δ : ℝ} {X : Sys Ω} : Tiny δ X → X.Over k ⊤
  mono {δ δ' : ℝ} {X : Sys Ω} : Tiny δ X → δ ≤ δ' → Tiny δ' X
  one {δ : ℝ} : 0 < δ → Tiny δ 1
  mul {δ : ℝ} {X Y : Sys Ω} : Tiny (δ / 3) X → Tiny (δ / 3) Y → Tiny δ (X * Y)
  covers {δ : ℝ} {X Y : Sys Ω} : Tiny (δ / 2) X → Y.Over k ⊤ → Sys.Covers k (δ / 2) X Y → Tiny δ Y
  flow {δ t : ℝ} {X : Sys Ω} : Tiny δ X → 0 < t → Tiny (max t 1 * δ) (φ.flow t X)

namespace Smallness
variable {φ : Flow k} (𝓣 : Smallness φ) (𝒰 : Ultrafilter I)

def Small (δ : ℝ) (N : I → Sys Ω) : Prop := ∀ᶠ n in 𝒰, 𝓣.Tiny δ (N n)

def Negligible (Z : I → Sys Ω) : Prop := ∀ δ > 0, 𝓣.Small 𝒰 δ Z

def Bounded (N : I → Sys Ω) : Prop := ∀ δ > 0, ∀ᶠ t : ℚ in 𝓝[>] 0, 𝓣.Small 𝒰 δ (φ.along t N)

def LeUpToNegligible (N M : I → Sys Ω) : Prop := ∃ P, 𝓣.Negligible 𝒰 P ∧ Under k 𝒰 N (P * M)

structure IsRuler (W : I → Sys Ω) : Prop where
  rich : k.Rich
  systems : Systems k 𝒰 W
  bounded : 𝓣.Bounded 𝒰 W
  big {ε : ℝ} {t : ℚ} : 0 < ε → 0 < t → ∃ δ > 0, ∀ N, 𝓣.Small 𝒰 δ N →
    ∃ P, 𝓣.Negligible 𝒰 P ∧ ∀ᶠ n in 𝒰, Sys.Covers k ε ((P * φ.along t W) n) (N n)
  add {s t : ℚ} : 0 < s → 0 < t → 𝓣.LeUpToNegligible 𝒰 (φ.along s W * φ.along t W) (φ.along (s + t) W)
  double : ∃ (B : I → Sys Ω) (R : ℝ), Systems k 𝒰 B ∧ (∀ᶠ n in 𝒰, (B n).size ≤ R * (B n).rank) ∧ 𝓣.LeUpToNegligible 𝒰 (φ.along 2 W) (W * B)
  part {S : I → Sys Ω} {t : ℚ} : 𝓣.Negligible 𝒰 S → 0 < t →
    ∃ P, 𝓣.Negligible 𝒰 P ∧ ∀ X, IsPart k 𝒰 X (S * φ.along t W) → Under k 𝒰 X (P * φ.along t W)
  quotient {Z : I → Sys Ω} {t : ℚ} : 𝓣.Negligible 𝒰 Z → 0 < t → ∃ P, 𝓣.Negligible 𝒰 P ∧ ∀ (T : I → Sys Ω) (κ : I → ℝ) (θ : ℝ), 𝓣.Bounded 𝒰 T →
    Systems k 𝒰 T → (∀ n, 0 < κ n) → θ ≤ 1 / 4 → hullIn k 𝒰 (T * (P * φ.along (2 * t) W)) κ 1 < θ →
      ∃ T', 𝓣.Bounded 𝒰 T' ∧ Systems k 𝒰 T' ∧ HasFewFunctionsInMean k 𝒰 (T' * (Z * φ.along t W)) κ 1 ∧ ∀ C κ', Systems k 𝒰 C → (∀ n, 0 < κ' n) → ∀ Λ ≥ 0,
        hullIn k 𝒰 (T * C) κ' Λ ≤ hullIn k 𝒰 (T' * C) κ' Λ + θ * Λ ∧ hullIn k 𝒰 (T' * C) κ' Λ ≤ 2 * hullIn k 𝒰 (T * C) κ' Λ
  ray {Z : I → Sys Ω} : 𝓣.Negligible 𝒰 Z → ∃ R μ, 𝓣.Bounded 𝒰 R ∧ Systems k 𝒰 R ∧ (∀ n, 0 < μ n) ∧ 15 / 16 ≤ hullIn k 𝒰 R μ 1 ∧
    (∃ C > 0, hullIn k 𝒰 (R * (Z * φ.along 2 W)) μ C < C / 16) ∧ ∃ t > (0 : ℚ), ∃ A > (0 : ℝ), ∃ P, 𝓣.Negligible 𝒰 P ∧
      ∀ C κ, Systems k 𝒰 C → (∀ n, 0 < κ n) → ∀ Λ ≥ 0, hullIn k 𝒰 (R * C) κ Λ ≤ A * hullIn k 𝒰 (P * φ.along t W * C) κ Λ

structure IsBase (h : (I → Sys Ω) → ℝ → ℝ) (P : I → Sys Ω) (κ : I → ℝ) (N : I → Sys Ω) : Prop where
  negligible : 𝓣.Negligible 𝒰 P
  pos (n) : 0 < κ n
  «over» : Systems k 𝒰 N
  eq {Λ : ℝ} : 0 ≤ Λ → hullIn k 𝒰 (P * N) κ Λ = h N Λ
  le {Y : I → Sys Ω} {σ c Λ : ℝ} : Tendsto (fun Λ => h N Λ / Λ) atTop (𝓝 0) → (∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N n)) →
    Tendsto (fun n => (Y n).rank / (P n * N n).rank) 𝒰 (𝓝 σ) →
    Tendsto (fun n => ((P n * N n).size - (Y n).size) / (P n * N n).rank / κ n) 𝒰 (𝓝 c) → 0 ≤ Λ → h N Λ ≤ σ * h Y Λ + c

structure Stable (W : I → Sys Ω) where
  rich : k.Rich
  D : ℝ
  nonneg : 0 ≤ D
  hull : (I → Sys Ω) → ℝ → ℝ
  bases {s : Set (I → Sys Ω)} : s.Countable → ∃ (P : I → Sys Ω) (κ : I → ℝ), (∀ n, (P n).Over k ⊤ ∧ ∃ m : ℕ, (P n).rank = (m : ℝ)⁻¹) ∧
    𝓣.Negligible 𝒰 P ∧ (∀ n, 0 < κ n) ∧ ∀ N ∈ s, Systems k 𝒰 N → 𝓣.IsBase 𝒰 hull P κ N
  small {N : I → Sys Ω} {Λ ε : ℝ} : Systems k 𝒰 N → 0 ≤ Λ → 0 < ε → ∃ δ > 0, ∀ Z, 𝓣.Small 𝒰 δ Z → hull (Z * N) Λ ≤ hull N Λ + ε
  flow {N : I → Sys Ω} {Λ : ℝ} {t : ℚ} : Systems k 𝒰 N → 0 ≤ Λ → 0 < t → hull (φ.along t N) ((t : ℝ) ^ D * Λ) = (t : ℝ) ^ D * hull N Λ
  ruler {Λ : ℝ} : 0 ≤ Λ → hull W Λ = min 1 Λ

end Smallness
end FormsAsCovers.Powers
