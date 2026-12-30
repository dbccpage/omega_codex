import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.OnePlaceOverPrime

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo IsPlaceOverPoint AtI Ine)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre chi Can IsEmbeddingOverBase Iso IsMarkedExtensionIso)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension CjP)
variable (l : ℕ) [Fact l.Prime]
section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Mx {n : ℕ} (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin n)) (pr : E →* AbsGaloisGroup₂ k) (x : Fin n → pr.ker) : Prop := Continuous pr ∧ Function.Surjective pr ∧
  ∀ (e : E) (c : Fin n), ∃ g : pr.ker, IsPadicPower₂ l (x (s (pr e) c)) (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
omit [Fact l.Prime] in
def InY (y : Fin 3 → Ω) (γ : Ω ≃ₐ[RatFunc k] Ω) : Prop := ∃ h : γ ∈ Geo k Ω,
  ∀ V : Subgroup (Geo k Ω), V.Normal → IsOpen (V : Set (Geo k Ω)) → (∃ a : ℕ, V.index = l ^ a) →
    (∀ (δ : Geo k Ω) (O : ValuationSubring Ω), Ine k O δ.1 → (AtI k O ∨ ∃ a, IsPlaceOverPoint k O a ∧ ∀ c, a ≠ y c) → δ ∈ V) → (⟨γ, h⟩ : Geo k Ω) ∈ V
def TrY (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) (y : Fin 3 → Kb k) (ι : Kb k →+* Ω) : Prop :=
  ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, Continuous π ∧ Function.Surjective π ∧ (∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (z : Kb k), ι (pr (π γ) z) = γ (ι z)) ∧
    (∀ γ, π γ = 1 ↔ InY l (ι ∘ y) γ) ∧ ∀ c, (∃ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (ι (y c)) ν) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (ι (y c)) ν → CjP l pr (x c) h (π ν)
end
def OnePlaceOrCMCusps (k : Type) [Field k] {n : ℕ} (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin n)) : Prop := HasOnePlaceOver l k ∨
  (∃ (F : IntermediateField k (Kb k)) (_ : NumberField F), IsCMField F ∧ F.fixingSubgroup ≤ s.ker) ∧ HasOnePlaceOver l (maximalRealSubfield k)
def PermutedCuspsLemma : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)) (ι : Kb k →+* Qb l),
    OnePlaceOrCMCusps l k s → ProP l pr.ker → MarkSys l α β x → Mx l s pr x → G1E l pr ι →
    (∃ y : Fin 3 → Kb k, Function.Injective y ∧ ∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) ∧ ∀ ε : ℕ+ → Kb k, Eps ε → ∃ h : ℤ_[l]ˣ,
      ∀ y : Fin 3 → Kb k, Function.Injective y → (∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) →
        ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω),
          IsEmbeddingOverBase k j → TrY l pr x ε h y j
def GenusZeroMarkedExtensionLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)), MarkSys l α β x → Mx l s pr x →
    IsOpen (s.ker : Set (AbsGaloisGroup₂ k)) ∧ ∃ y : Fin 3 → Kb k, Function.Injective y ∧ ∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)
def ThreePointLineLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)) (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) (y : Fin 3 → Kb k)
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω)
    (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [Pf E₀] (pr₀ : E₀ →* AbsGaloisGroup₂ k) (x₀ : Fin 3 → pr₀.ker), Eps ε → Function.Injective y →
    (∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) → IsEmbeddingOverBase k j → Continuous pr₀ → IsProLTripodExtension l pr₀ x₀ ε h →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker) (θ : pr.ker ≃* pr₀.ker),
      Mx l s pr x ∧ TrY l pr x ε h y j ∧ Iso s.ker pr₀ pr x₀ x θ
def TwoMarkedExtensionsLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (E E' : Type) [Group E] [TopologicalSpace E] [Pf E] [Group E'] [TopologicalSpace E'] [Pf E']
    (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (n : ℕ) (x : Fin (n + 2) → pr.ker) (x' : Fin (n + 2) → pr'.ker) (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin (n + 2)))
    (S : Set (Ideal (𝓞 (Kb k)))), Fre l ![x 0, x 1] → Mx l s pr x → Mx l s pr' x' →
    (∀ w ∈ S, w.IsMaximal ∧ (l : 𝓞 (Kb k)) ∈ w ∧ ∃ θ, Iso (w.inertia (AbsGaloisGroup₂ k) ⊓ s.ker) pr pr' x x' θ) →
    ((∀ w : Ideal (𝓞 (Kb k)), w.IsMaximal → (l : 𝓞 (Kb k)) ∈ w → w ∈ S) ∨ S.Nonempty ∧ OnePlaceOrCMCusps l k s) → ∃ Φ : E' ≃* E, IsMarkedExtensionIso pr pr' x x' Φ
def PermutationActionRealised : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)), IsOpen (s.ker : Set (AbsGaloisGroup₂ k)) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker),
      ProP l pr.ker ∧ MarkSys l α β x ∧ Mx l s pr x ∧ ∀ ι, G1E l pr ι
end ProPGrothendieck.MeasureValuedCocycles
