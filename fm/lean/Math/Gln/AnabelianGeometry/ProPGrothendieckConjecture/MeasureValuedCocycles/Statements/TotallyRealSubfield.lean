import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.MarkedExtensions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase Fre)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension)
variable (l : ℕ) [Fact l.Prime]
def RealSubfieldOnePlaceCase : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)),
    HasOnePlaceOver l (maximalRealSubfield k) → ProP l pr.ker → MarkSys l α β x → Mx l s pr x → (∀ ι : Kb k →+* Qb l, G1E l pr ι) →
    (∃ y : Fin 3 → Kb k, Function.Injective y ∧ ∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) ∧ ∀ ε : ℕ+ → Kb k, Eps ε →
      ∀ y : Fin 3 → Kb k, Function.Injective y → (∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) →
        ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω),
          IsEmbeddingOverBase k j → ∃ h : ℤ_[l]ˣ, TrY l pr x ε h y j
def SU : Prop := ∀ (lg : ℂ_[l] → ℂ_[l]) (I : Type) [Fintype I] (H : Subgroup (padicInertiaSubgroup l)) (η : I → padicInertiaSubgroup l → ℂ_[l]) (k : I → ℤ) (z c : I → ℂ_[l])
    (S : Subalgebra ℚ_[l] ℂ_[l]), IsPadicLogOnNormOne lg → IsOpen (H : Set (padicInertiaSubgroup l)) → FiniteDimensional ℚ_[l] S → (∀ i, z i ≠ 0) →
    (∀ i, ∀ σ ∈ H, η i σ ∈ S ∧ η i σ * z i = AbsoluteGrothendieck.FreeProPHodgeTateWeights.cyclotomicCharPow l σ (k i) * σ • z i) → (∀ σ ∈ H, ∑ i, c i * lg (η i σ) = 0) → ∑ i, c i * k i = 0
def RationalTripodExtension : Prop := l ≠ 2 → ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ ℚ) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ι : Kb ℚ →+* Qb l)
    (A : FreePair₂ l pr.ker) (d : AbsGaloisGroup₂ ℚ → E), MarkSys l α β x → AbsoluteGrothendieck.GenusZeroProLGluing.IsMarkedExtension₂ l (AbsoluteGrothendieck.GenusZeroProLGluing.chi l ℚ) pr x → G1E l pr ι → A.x (ofAdd 1) = x 0 → A.y (ofAdd 1) = x 1 →
    (∀ g, pr (d g) = g) → A.IsNormalisedAction₂ ⊤ (fun g => MulAut.conjNormal (d g)) → A.HasCarryWeights fun g => MulAut.conjNormal (d g)
def BaseChangeExtensionComparison : Prop := ∀ (k : Type) [Field k] [NumberField k] (κ : Kb ℚ ≃+* Kb k) (E₀ E : Type) [Group E₀] [TopologicalSpace E₀] [Pf E₀] [Group E] [TopologicalSpace E] [Pf E]
    (pr₀ : E₀ →* AbsGaloisGroup₂ ℚ) (pr : E →* AbsGaloisGroup₂ k) (x₀ : Fin 3 → pr₀.ker) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb ℚ) (h : ℤ_[l]ˣ), Eps ε → Continuous pr₀ → Continuous pr →
    IsProLTripodExtension l pr₀ x₀ ε h → IsProLTripodExtension l pr x (fun M => κ (ε M)) h → ∃ θ : pr.ker ≃* pr₀.ker, Continuous θ ∧ (∀ c, IsConj (θ (x c)) (x₀ c)) ∧
      ∀ e : E, ∃ e₀ : E₀, (∀ z, κ (pr₀ e₀ z) = pr e (κ z)) ∧ ∀ f, θ (MulAut.conjNormal e f) = MulAut.conjNormal e₀ (θ f)
def UniformUnitExponentExists : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k), Eps ε → ∃ h : ℤ_[l]ˣ,
    ∀ (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin (1 + 2))) (E₀ E : Type) [Group E₀] [TopologicalSpace E₀] [Pf E₀] [Group E] [TopologicalSpace E] [Pf E]
      (pr₀ : E₀ →* AbsGaloisGroup₂ k) (pr : E →* AbsGaloisGroup₂ k) (x₀ : Fin 3 → pr₀.ker) (M : MarkedFreeProPExtension (cy l k (Kb k)) s pr.ker E) (U : Subgroup (AbsGaloisGroup₂ k)) (θ : pr.ker ≃* pr₀.ker),
      Continuous pr₀ → IsProLTripodExtension l pr₀ x₀ ε h → (∀ e, M.π e = pr e) → (∀ q, M.j q = q) → IsOpen (U : Set (AbsGaloisGroup₂ k)) →
      AbsoluteGrothendieck.GenusZeroProLGluing.Iso U pr₀ pr x₀ (fun c => M.c c (ofAdd 1)) θ → Gd M
open scoped Pointwise in
def PadicEmbeddingOfPrime : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : Ideal (𝓞 (Kb k))), w.IsMaximal → (l : 𝓞 (Kb k)) ∈ w →
    ∃ ι : Kb k →+* Qb l, MulAction.stabilizer (AbsGaloisGroup₂ k) w ≤ Dk l ι ⊤
end ProPGrothendieck.MeasureValuedCocycles
