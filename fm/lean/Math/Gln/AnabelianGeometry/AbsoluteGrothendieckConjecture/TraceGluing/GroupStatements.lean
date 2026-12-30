import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceGluing.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.AdicCharacterTraces
open AbsoluteGrothendieck.GenusZeroProLGluing (A1 Iso Eqv)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Pre0 IsCyclotomicMarking)
noncomputable section

def AlgebraicFormsSpan : Prop := ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ] (ρ : Γ →* A) (ι : Type) [Finite ι] (B : ι → Submodule K A),
    (∀ i : ι, IsClosed {w : Γ | ρ w ∈ B i}) → Dense {w : Γ | ∃ i : ι, ρ w ∈ B i} →
    ∃ (i : ι) (H : Subgroup Γ), IsOpen (H : Set Γ) ∧ ∀ w ∈ H, ρ w ∈ B i
def CharacteristicSubgroupsCofinal : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (n : ℕ) (x : Fin n → pr.ker), Continuous pr → GeneratesDenseSubgroup x → (∀ N : Subgroup E, Chr pr N → N.Normal) ∧
    ∀ U : Set pr.ker, U ∈ nhds (1 : pr.ker) → ∃ N : Subgroup E, Chr pr N ∧ ∀ f : pr.ker, (f : E) ∈ N → f ∈ U
def CentraliserProperties : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (m : ℕ) (x : Fin (m + 3) → pr.ker), Continuous pr → Pre0 pr.ker (fun c : Fin (m + 3) => (x c : E)) →
    GeneratesDenseSubgroup x ∧ ProfiniteSurfaceGroupLocal.FreeAll (fun c : Fin (m + 2) => x c.castSucc) ∧ Subgroup.center pr.ker = ⊥
def Hopf_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (F₀ : Type) [Group F₀] [TopologicalSpace F₀] [IsTopologicalGroup F₀] [CompactSpace F₀] [T2Space F₀]
    [TotallyDisconnectedSpace F₀]
    (r : ℕ) (b : Fin r → F) (b₀ : Fin r → F₀) (q : F₀ →* F), ProfiniteSurfaceGroupLocal.FreeAll b → ProfiniteSurfaceGroupLocal.FreeAll b₀ → Continuous q →
    Function.Surjective q → Function.Injective q
def StabilityStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker),
    Continuous pr → Continuous pr' → IsCyclotomicMarking pr (fun c : Fin n => (x c : E)) → IsCyclotomicMarking pr' (fun c : Fin n => (x' c : E')) →
    Stab x x'

variable (l : ℕ) [Fact l.Prime]

def FinitenessProperties : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (n : ℕ) (x : Fin n → pr.ker) (N : Subgroup E) [N.Normal], Continuous pr → GeneratesDenseSubgroup x → N ≤ pr.ker →
    IsOpen {f : pr.ker | (f : E) ∈ N} → FiniteDimensional ℚ_[l] (ContinuousLadicHoms l N) ∧
    (∀ e e' : E, act l N (e * e') = act l N e * act l N e') ∧ (∀ e ∈ N, act l N e = 1) ∧ Continuous (Tr l N)
def WeightOneOccurs : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (m : ℕ) (x : Fin (m + 3) → pr.ker) (N : Subgroup E) [N.Normal], Continuous pr →
    Pre0 pr.ker (fun c : Fin (m + 3) => (x c : E)) → N ≤ pr.ker → IsOpen {f : pr.ker | (f : E) ∈ N} → Tr l N 1 ≠ 0
def InnerAutomorphismsKeepTraces : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (n : ℕ) (x : Fin n → pr.ker) (g : pr.ker), Continuous pr → GeneratesDenseSubgroup x → PreservesClassesAndTraces l pr x (MulAut.conj g)
def FormStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (N : Subgroup E) [N.Normal], Continuous pr → Function.Surjective pr → N ≤ pr.ker →
    IsOpen {f : pr.ker | (f : E) ∈ N} →
    (∃ EN : Subgroup E, EN.Normal ∧ IsOpen (EN : Set E) ∧ EN ⊓ pr.ker = N ∧
      ∀ e ∈ EN, ∀ f ∈ pr.ker, e * f * e⁻¹ * f⁻¹ ∈ N) ∧
    ∀ (EN : Subgroup E) (δ : MulAut pr.ker), IsOpen (EN : Set E) → EN ⊓ pr.ker = N →
      (TrEq l pr N δ ↔ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H ≤ EN.map pr ∧ ∀ e ∈ EN, pr e ∈ H →
        ∀ s : pr.ker, Tr l N ((δ s : E) * e) = Tr l N ((s : E) * e))
def CentralFormStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* G)
    (N : Subgroup E) [N.Normal] (δ : MulAut pr.ker), Continuous pr → Function.Surjective pr → N ≤ pr.ker →
    IsOpen {f : pr.ker | (f : E) ∈ N} → (∀ z ∈ pr.ker, (∀ f ∈ pr.ker, z * f * z⁻¹ * f⁻¹ ∈ N) → z ∈ N) →
    (TrEq l pr N δ ↔ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ e : E, pr e ∈ H →
      (∀ f ∈ pr.ker, e * f * e⁻¹ * f⁻¹ ∈ N) → ∀ s : pr.ker, Tr l N ((δ s : E) * e) = Tr l N ((s : E) * e))
def LevelStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* G) (pr' : E' →* G) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (𝒟 : Set (Subgroup G)) (S : Finset (Subgroup E')), Continuous pr → Function.Surjective pr → Continuous pr' → Function.Surjective pr' → GeneratesDenseSubgroup x' → Stab x x' →
    Dense {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} →
    (∀ D ∈ 𝒟, ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' x x' θ) → (∀ N' ∈ S, Chr pr' N') →
    ∃ θ : pr'.ker ≃* pr.ker, IsMarkedKernelIso x x' θ ∧ ∀ (N : Subgroup E) [N.Normal] (N' : Subgroup E') [N'.Normal],
      N' ∈ S → Cor θ N N' → TrI l θ N N'
def Cpt_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* G) (pr' : E' →* G) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker),
    Continuous pr → Continuous pr' → GeneratesDenseSubgroup x' →
    (∀ S : Finset (Subgroup E'), (∀ N' ∈ S, Chr pr' N') → ∃ θ : pr'.ker ≃* pr.ker, IsMarkedKernelIso x x' θ ∧
      ∀ (N : Subgroup E) [N.Normal] (N' : Subgroup E') [N'.Normal], N' ∈ S → Cor θ N N' → TrI l θ N N') →
    ∃ θ : pr'.ker ≃* pr.ker, Star l x x' θ
def Two_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* G) (pr' : E' →* G) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker),
    Continuous pr → Function.Surjective pr → Continuous pr' → Function.Surjective pr' → GeneratesDenseSubgroup x' → Stab x x' →
    (∀ (e : E) (e' : E') (θ : pr'.ker ≃* pr.ker), pr e = pr' e' → Star l x x' θ → Star l x x' (pairConjActionOnIso e e' θ)) ∧
    ∀ θ θ₁ : pr'.ker ≃* pr.ker, Star l x x' θ → Star l x x' θ₁ → PreservesClassesAndTraces l pr' x' (θ₁.trans θ.symm)
def LimitProperties : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* G) (pr' : E' →* G) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (𝒟 : Set (Subgroup G)), Continuous pr → Function.Surjective pr → Continuous pr' → Function.Surjective pr' → GeneratesDenseSubgroup x' → Stab x x' →
    Dense {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} →
    (∀ D ∈ 𝒟, ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' x x' θ) →
    (∃ θ : pr'.ker ≃* pr.ker, Star l x x' θ) ∧
    (∀ (e : E) (e' : E') (θ : pr'.ker ≃* pr.ker), pr e = pr' e' → Star l x x' θ → Star l x x' (pairConjActionOnIso e e' θ)) ∧
    ∀ θ θ₁ : pr'.ker ≃* pr.ker, Star l x x' θ → Star l x x' θ₁ → PreservesClassesAndTraces l pr' x' (θ₁.trans θ.symm)
def CoreStatement₂ : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pr : E →* G) (pr' : E' →* G) (n : ℕ) (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (𝒟 : Set (Subgroup G)), Continuous pr → Function.Surjective pr → Continuous pr' → Function.Surjective pr' → GeneratesDenseSubgroup x' → Stab x x' →
    Dense {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} →
    (∀ D ∈ 𝒟, ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' x x' θ) → ClassTracePreservingAutsInner l pr' x' → ∃ θ : pr'.ker ≃* pr.ker, Iso ⊤ pr pr' x x' θ

end
end AbsoluteGrothendieck.AdicCharacterTraces
