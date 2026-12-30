import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.MarkedExtensions

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out Iso IsMarkedExtensionIso IsMarkedMap)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension ThricePuncturedLineConclusion CjP)
variable (l : ℕ) [Fact l.Prime]
def ExistsLocalFixedField : Prop := ∀ (k : Type) [Field k] [NumberField k] (ι : Kb k →+* Qb l) (U : Subgroup (AbsGaloisGroup₂ k)), IsOpen (U : Set (AbsGaloisGroup₂ k)) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ_[l] K) (_ : Algebra K (Qb l)) (_ : IsScalarTower ℚ_[l] K (Qb l)) (_ : Algebra k K)
      (_ : Algebra.IsAlgebraic K (Qb l)) (Γ : Subgroup (padicAbsGaloisGroup l)), IsOpen (Γ : Set (padicAbsGaloisGroup l)) ∧
      (∀ τ : padicAbsGaloisGroup l, τ ∈ Γ ↔ ∀ c : K, τ (algebraMap K (Qb l) c) = algebraMap K (Qb l) c) ∧ IsEmbeddingOverBase K ι ∧
      (∀ τ ∈ Γ, ∃ σ ∈ U, ∀ z : Kb k, ι (σ z) = τ (ι z)) ∧ Dk l ι Γ = Dk l ι ⊤ ⊓ U
def LineGroupIsMarkedExtension₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker)
    (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω), Eps ε → Continuous pr → IsProLTripodExtension l pr x ε h → IsEmbeddingOverBase k j →
    ∃ (z : Fin 2 → pr.ker) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), Fre l z ∧ IsMarkedMap pr ε z k (![0, 1] : Fin 2 → k) j π ∧ Function.Surjective π ∧
      (∀ γ, π γ = 1 ↔ InL l k (![0, 1] : Fin 2 → k) γ) ∧ (∀ c : Fin 2, CjP l pr (x c.castSucc) h (z c : E)) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => j (ε M)) ν → CjP l pr (x 2) h (π ν)
def LocalGroupLineGroupComparison : Prop := ∀ (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k) (ι : Kb k →+* Qb l) (K : Type) [Field K] [Algebra k K] [Algebra K (Qb l)]
    [Algebra.IsAlgebraic K (Qb l)] (Γ : Subgroup (padicAbsGaloisGroup l)) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (ρ : Γ →* MulAut F) (x : Fin 3 → F)
    (h h' : ℤ_[l]ˣ) (E' : Type) [Group E'] [TopologicalSpace E'] [Pf E'] (pr' : E' →* AbsGaloisGroup₂ k) (x' : Fin 3 → pr'.ker),
    Eps ε → IsEmbeddingOverBase K ι → (Fre l fun c : Fin 2 => x c.castSucc) → ThricePuncturedLineLocalQuotient l K ρ x (fun M => ι (ε M)) h → Continuous pr' → IsProLTripodExtension l pr' x' ε h' →
    ∃ θ : pr'.ker ≃* F, Continuous θ ∧ (h' = h → ∀ c, IsConj (θ (x' c)) (x c)) ∧
      ∀ σ : Γ, ∃ e' : E', (e', σ.1) ∈ Gam pr' l ι ∧ ∀ f : pr'.ker, θ (MulAut.conjNormal e' f) = ρ σ (θ f)
def ExistsHodgeTateLocalLine : Prop := l ≠ 2 → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F)
    (α β : Fin 0 → F) (x : Fin 3 → F), ProP l F ∧ MarkSys l α β x ∧ IsLine1 l ρ x ∧
    ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb l)
      (Γ : Subgroup (padicAbsGaloisGroup l)) (θ : pr.ker ≃* F), IsOpen (Γ : Set (padicAbsGaloisGroup l)) → Continuous pr → Continuous θ →
      (∀ τ ∈ Γ, ∃ e : E, (e, τ) ∈ Gam pr l ι ∧ ∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ ⟨τ, Subgroup.mem_top τ⟩ (θ f)) → G1E l pr ι
def PuncturedLineGroupSurjection : Prop := ∀ (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) (y : Fin 3 → Kb k)
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω)
    (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [Pf E₀] (pr₀ : E₀ →* AbsGaloisGroup₂ k) (x₀ : Fin 3 → pr₀.ker), Eps ε → Function.Injective y →
    IsEmbeddingOverBase k j → Continuous pr₀ → IsProLTripodExtension l pr₀ x₀ ε h →
    ∃ π : Geo k Ω →* pr₀.ker, Continuous π ∧ Function.Surjective π ∧ (∀ γ : Geo k Ω, π γ = 1 ↔ InY l (j ∘ y) γ.1) ∧
      (∀ T : Ω ≃ₐ[RatFunc k] Ω, (∀ c, T (j (y c)) = j (y c)) → ∃ e : E₀, (∀ z, j (pr₀ e z) = T (j z)) ∧
        ∀ γ γ' : Geo k Ω, γ'.1 = T * γ.1 * T⁻¹ → π γ' = MulAut.conjNormal e (π γ)) ∧
      ∀ c, (∃ ν : Geo k Ω, Can k (fun M : ℕ+ => j (ε M)) (j (y c)) ν.1) ∧
        ∀ ν : Geo k Ω, Can k (fun M : ℕ+ => j (ε M)) (j (y c)) ν.1 → CjP l pr₀ (x₀ c) h (π ν : E₀)
omit [Fact l.Prime] in
def ExistsPermutedPoints : Prop := ∀ (k : Type) [Field k] [NumberField k] (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)), IsOpen (s.ker : Set (AbsGaloisGroup₂ k)) →
    ∃ y : Fin 3 → Kb k, Function.Injective y ∧ ∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)
end ProPGrothendieck.MeasureValuedCocycles
