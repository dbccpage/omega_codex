import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
noncomputable section
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 ι κ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Ab
variable (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

structure IsExps (χ : Char p 𝒢) (k : Emb p K → ℤ) (s : ι → Γ p) (h : ι → Γ p → ℂ_[p]) : Prop where
  wts : HasIntegerWeights (χ.on A.art) k
  exp : ∀ i, IsExp K z (A.toGal χ) (s i) (k (emb K (s i))) (h i)

structure IsReciprocityClassMap (G : Cover p K ι) (y : Char p 𝒢 → (Γ p → ℂ_[p]) [⋀^ι]→ₗ[ℂ_[p]] M p ι) : Prop where
  congr : ∀ χ h h', (∀ i, ∀ g ∈ comm K, h i g = h' i g) → y χ h = y χ h'
  integral : ∀ h : ι → Char p 𝒢 → Γ p → ℂ_[p], (∀ i, A.IsFamCocycle (h i)) →
    ∃ α, IsFam (CompletedUnramifiedIntegers p K) α ∧ ∀ χ, A.Reg χ → y χ (h · χ) = α χ
  recip : ∀ (s : ι → Γ p) (v : G.X), G.IsBase (emb K ∘ s) v → ∃ a : 𝒢, ∀ χ k h, A.Reg χ → A.IsExps z χ k s h →
    y χ h - χ.toC a • G.F z (emb K ∘ s) v (χ.on A.art) k ∈ G.cob U (χ.on A.art U.π)
  split : ∀ g : ι → Γ p, (∀ j, g j ∈ comm K) → ∃ ν : Char p 𝒢 → M p ι →L[ℂ_[p]] ℂ_[p],
    (∀ α, IsFam (CompletedUnramifiedIntegers p K) α → (fun χ => ν χ (α χ)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧ (∀ χ, ∀ α ∈ G.cob U (χ.on A.art U.π), ν χ α = 0) ∧
    ∀ χ h, A.Reg χ → (∀ i, IsCocycle K (A.toGal χ) (h i)) → ν χ (y χ h) = (Matrix.of fun i j => h i (g j)).det

structure IsDualMap (s : ι → Γ p) (s' : κ → Γ p) (Θ : Char p 𝒢 → (Γ p → ℂ_[p]) [⋀^κ]→ₗ[ℂ_[p]] ((ι → comm K) → ℂ_[p])) : Prop where
  congr : ∀ χ h h', (∀ i, ∀ g ∈ comm K, h i g = h' i g) → Θ χ h = Θ χ h'
  integral : ∀ h : κ → Char p 𝒢 → Γ p → ℂ_[p], (∀ i, A.IsFamCocycle (h i)) →
    ∀ g, ∃ f ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ, A.Reg χ → Θ χ (h · (A.eps / χ)) g = f χ
  value : ∃ C : ℂ_[p], ‖C‖ * rootDisc p K = 1 ∧ ∀ χ k h h', A.IsExps z χ k s h → A.IsExps z (A.eps / χ) (1 - k) s' h' →
    (∃ a ≠ 0, smooth (χ.on A.art) k a ≠ 1) → ∀ g, Θ χ h' g =
      (-1) ^ (∑ i, k (emb K (s' i))) * C * gammaStar z U (χ.on A.art) k * (Matrix.of fun i j => h i (g j)).det

end Ab

def Unif.IsLubinTateType (U : Unif p K) (I : ι → Emb p K) (I' : κ → Emb p K) : Prop :=
  Function.Bijective (Sum.elim I I') ∧ ∃ f r, 2 ≤ f ∧ f ∣ U.f ∧ ∀ τ, τ ∈ Set.range I ↔ U.d τ ≡ r [MOD f]

def Cover.bracket (G : Cover p K ι) (z : P.Roots p) (I : ι → Emb p K) (v : G.X) (Ψ : K → ℂ_[p]) (k : Emb p K → ℤ) : M p ι :=
  (∏ τ, (k τ - 1).toNat.factorial * G.per z v τ ^ k τ) • G.frac I v Ψ k

structure Cover.IsFourier (z : P.Roots p) (U : Unif p K) (G : Cover p K ι) (G' : Cover p K κ) (I : ι → Emb p K)
    (I' : κ → Emb p K) (v : G.X) (v' : G'.X) (𝔉 : M p ι →L[ℂ_[p]] M p κ) : Prop where
  isOver : M.IsOver (CompletedUnramifiedIntegers p K) 𝔉
  act : ∀ α, G'.act U.π (𝔉 (G.act U.π α)) = ((p : ℂ_[p]) ^ U.f / algChar 1 U.π) • 𝔉 α
  value : ∃ C : ℂ_[p], ‖C‖ * rootDisc p K = 1 ∧ ∀ Ψ k, IsSchwartz Ψ → (∀ τ, 1 ≤ k τ ↔ τ ∈ Set.range I) →
    𝔉 (G.bracket z I v Ψ k) = ((-1) ^ (∑ i, k (I i)) * C) • G'.bracket z I' v' (fourier z Ψ) (1 - k)

end ArtinSoluble.C.Rec
