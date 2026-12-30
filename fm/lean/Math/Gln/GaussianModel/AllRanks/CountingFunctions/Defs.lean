import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.LayersEntropy
import Gln.GaussianModel.MaassForms.Variety.SlowSequences

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
export Maass.Varieties.Printed.Counting (ent)

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {I : Type}

theorem sys_emb_source (σ : SitedFieldEmbedding Ω Ω') (N A : Ω.Sub Unit) : sys (σ (sys N A).source) (σ (sys N A).kernel) = sys (σ N) (σ A) := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm N A
  rw [a, b, σ.map_perm, σ.map_perm, sys_perm]

def sysMap (σ : SitedFieldEmbedding Ω Ω') : Sys Ω →* Sys Ω' where
  toFun X := sys (σ X.source) (σ X.kernel)
  map_one' := by rw [Sys.one_def, sys_emb_source, Sys.one_def]; simp
  map_mul' X Y := by
    obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    rw [sys_mul n a n' a', sys_emb_source, sys_emb_source, sys_emb_source, sys_mul (σ.on n) (σ.on a) (σ.on n') (σ.on a')]; simp

@[simp] theorem sysMap_sys (σ : SitedFieldEmbedding Ω Ω') (N A : Ω.Sub Unit) : sysMap σ (sys N A) = sys (σ N) (σ A) := sys_emb_source σ N A

structure Scaling (k : SubField Ω) where
  emb : ℝ → SitedFieldEmbedding Ω Ω
  emb_one {ι : Type} [Finite ι] (X : Ω.Sub ι) : emb 1 X = X
  emb_mul {ι : Type} [Finite ι] {s t : ℝ} : 0 < s → 0 < t → ∀ X : Ω.Sub ι, emb (s * t) X = emb s (emb t X)
  emb_const {ι : Type} [Finite ι] (t : ℝ) {X : Ω.Sub ι} : k X → emb t X = X

namespace Scaling
variable (φ : Scaling k)

def flow (t : ℝ) : Sys Ω →* Sys Ω := sysMap (φ.emb t)

def box (B : Sys Ω) (a b : ℤ) : Sys Ω := ∏ l ∈ Finset.Ico a b, φ.flow (2 ^ l) B

def Scales (h : Height k ⊤) : Prop :=
  ∀ (A : Ω.Sub Unit) ⦃t T : ℝ⦄, 0 < t → 0 ≤ T → tiltHt (t * T) (h.emb (φ.emb t A)) = t * tiltHt T (h.emb A)

end Scaling

section
variable (k) (𝒰 : Ultrafilter I) (Y X : I → Sys Ω)

def Systems : Prop := ∀ᶠ n in 𝒰, (X n).Over k ⊤

def IsPart : Prop := ∃ σ > 0, ∀ᶠ n in 𝒰, (Y n).IsSub k (X n) ∧ σ * (X n).rank ≤ (Y n).rank

def hullIn (κ : I → ℝ) (Λ : ℝ) : ℝ := limUnder (𝒰 : Filter I) fun n => (X n).hull k (Λ * κ n) / κ n

end

structure IsMeter (k : SubField Ω) (m : Sys Ω → ℝ → ℝ) : Prop where
  ruzsa {X V : Sys Ω} {u Λ t : ℝ} : X.Over k ⊤ → V.Over k ⊤ → 0 < u → 0 < Λ → 0 < t →
    m V (t * Λ) / (t * Λ) + X.hull k u / u ≤ 1 + (X * V).hull k Λ / Λ + m X (t * u) / (t * u)

abbrev Sizes (k : SubField Ω) := Finset (Height k ⊤)

namespace Sizes
variable (H : Sizes k) (𝒰 : Ultrafilter I)

def tilt (X : Sys Ω) (T : ℝ) : ℝ := ∑ h ∈ H, h.tilt X T

structure Size (X : Sys Ω) (s : ℝ) : Prop where
  «over» : X.Over k ⊤
  le {T : ℝ} : 0 ≤ T → H.tilt X T ≤ s

def Within (N : I → Sys Ω) (T s : ℝ) : Prop := ∀ᶠ n in 𝒰, (N n).Over k ⊤ ∧ H.tilt (N n) T ≤ s

def Bounded (N : I → Sys Ω) : Prop := ∃ s, ∀ T > 0, H.Within 𝒰 N T s

def Negligible (Z : I → Sys Ω) : Prop := ∀ s > 0, H.Within 𝒰 Z 1 s

structure Gains (d C : ℕ) (V : Sys Ω) (t : ℝ) : Prop where
  «over» : V.Over k ⊤
  pos : 0 < t
  le {X : Sys Ω} {Λ K T : ℝ} : X.Over k ⊤ → 0 < Λ → Λ ≤ X.hull k Λ → 2 ≤ K → 0 < T → K ^ C * (1 + H.tilt X T) ≤ T →
    (1 - K⁻¹) * (Λ * (t / T) ^ d) ≤ (X * V).hull k (Λ * (t / T) ^ d)

structure UpLow (d : ℕ) (𝒯 : Sys Ω → Prop) : Prop where
  mul {X Y : Sys Ω} : 𝒯 X → 𝒯 Y → 𝒯 (X * Y)
  dense {A : Ω.Sub Unit} {ε : ℝ} : A ≠ ⊤ → 0 < ε → ∃ A' s, dist A' A < ε ∧ 𝒯 (sys ⊤ A') ∧ H.Size (sys ⊤ A') s
  up : ∃ C, ∀ N t, 𝒯 N → 2 ≤ t → H.Size N t → ∃ O, 𝒯 O ∧ H.Size O C ∧ ent k (O * N) ≤ ent k O + d * Real.log t + C
  low : ∃ C : ℕ, ∃ᶠ t : ℝ in atTop, ∃ V, 𝒯 V ∧ H.Size V (C * t) ∧ H.Gains d C V t

end Sizes

variable (φ : Scaling k) (H : Sizes k) (𝒰 : Ultrafilter I) (d : ℕ)

structure Rough (B : I → Sys Ω) : Prop where
  rich : k.Rich
  scales : ∀ h ∈ H, φ.Scales h
  upLow : ∃ 𝒯, H.UpLow d 𝒯
  bounded : H.Bounded 𝒰 B
  size_le : ∀ᶠ n in 𝒰, (B n).size ≤ 2 ^ d * (B n).rank
  gains : ∃ C, ∀ᶠ a : ℕ in atTop, ∀ᶠ n in 𝒰, H.Gains d C (φ.box (B n) 0 a) (2 ^ a)

structure Stable where
  rich : k.Rich
  scales : ∀ h ∈ H, φ.Scales h
  hull : (I → Sys Ω) → ℝ → ℝ
  bases {s : Set (I → Sys Ω)} : s.Countable → ∃ P κ, H.Negligible 𝒰 P ∧ (∀ n, 0 < κ n) ∧ ∀ N ∈ s, Systems k 𝒰 N → ∀ Λ ≥ 0,
    hullIn k 𝒰 (P * N) κ Λ = hull N Λ
  small {N : I → Sys Ω} {Λ ε : ℝ} : Systems k 𝒰 N → 0 ≤ Λ → 0 < ε → ∃ δ > 0, ∀ Z, H.Within 𝒰 Z 1 δ → hull (Z * N) Λ ≤ hull N Λ + ε
  flow {N : I → Sys Ω} {Λ : ℝ} : Systems k 𝒰 N → 0 ≤ Λ → hull (fun n => φ.flow 2 (N n)) (2 ^ d * Λ) = 2 ^ d * hull N Λ
  big : ∃ W v, H.Bounded 𝒰 W ∧ 0 < v ∧ ∀ Λ ≥ 0, hull W Λ = min v Λ

variable {φ H 𝒰 d}

structure Stable.IsBase (𝓢 : Stable φ H 𝒰 d) (P : I → Sys Ω) (κ : I → ℝ) (N : I → Sys Ω) : Prop where
  negligible : H.Negligible 𝒰 P
  pos (n) : 0 < κ n
  «over» : Systems k 𝒰 N
  eq {Λ : ℝ} : 0 ≤ Λ → hullIn k 𝒰 (P * N) κ Λ = 𝓢.hull N Λ
  le {Y : I → Sys Ω} {σ c Λ : ℝ} : H.Bounded 𝒰 N → (∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N n)) →
    Tendsto (fun n => (Y n).rank / (P n * N n).rank) 𝒰 (𝓝 σ) →
    Tendsto (fun n => ((P n * N n).size - (Y n).size) / (P n * N n).rank / κ n) 𝒰 (𝓝 c) → 0 ≤ Λ → 𝓢.hull N Λ ≤ σ * 𝓢.hull Y Λ + c

end Grand.Count
