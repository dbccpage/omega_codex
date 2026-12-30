import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Statement

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Geo uu)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def Pol {F : Type} [Group F] [TopologicalSpace F] : ℕ → (F → ℤ_[l]) → Prop
  | 0, f => f = 0
  | m + 1, f => Continuous f ∧ ∀ g : F, Pol m (fun y : F => f (y * g) - f y)
def Sep_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin r → F), Fre l b →
    ∀ g : F, g ≠ 1 → ∃ (m : ℕ) (f : F → ℤ_[l]), Pol l m f ∧ f g ≠ f 1
def Core_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[l]ˣ)
    (A : Type) [Group A] (w : A →* ℤ_[l]ˣ) (J : ℕ → Subgroup A) (I : ℕ → Type) (φ : ∀ m : ℕ, I m → A → ℤ_[l]),
    Filt l w J I φ →
    (∀ (β a : A), ¬ IsOfFinOrder (w β) → w a = 1 → a * β = β * a → a = 1) ∧
    ∀ (ρ ρ' : G →* A) (G' : Subgroup G) (𝒟 : Set (Subgroup G)), Continuous χ → (∀ σ : G, w (ρ σ) = χ σ) → (∀ σ : G, w (ρ' σ) = χ σ) →
      (∀ (m : ℕ) (i : I m), Continuous fun σ : G => φ m i (ρ σ * (ρ' σ)⁻¹)) → Cov l χ G' 𝒟 →
      (∀ D ∈ 𝒟, ∃ a : A, w a = 1 ∧ ∀ σ ∈ D, ρ σ * a = a * ρ' σ) →
      (∃ D ∈ 𝒟, ∀ σ ∈ D, ρ σ = ρ' σ) → ρ = ρ'
def Cen_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin (r + 2) → F), Fre l b →
    (∀ (i : Fin (r + 2)) (g : F), g * b i = b i * g → ∃ u : ℤ_[l], IsPadicPower₂ l (b i) u g) ∧ Subgroup.center F = ⊥ ∧
    ∀ a : Fin (r + 2) → ℤ_[l], ∃ lam : F → ℤ_[l], IsHom l ⊤ lam ∧ ∀ i : Fin (r + 2), lam (b i) = a i
def Bel_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin (r + 2) → F), Fre l b →
    ∃ B : Subgroup (ScalarAutGroup l F),
      (∀ (β : MulAut F) (u : ℤ_[l]ˣ), Continuous β →
        (∀ c : Fin (r + 2), ∃ g : F, IsPadicPower₂ l (b c) (u : ℤ_[l]) (g * β (b c) * g⁻¹)) →
        ∃ q ∈ B, q.1.2 = u ∧ ∃ h : F, ∀ y : F, q.1.1 y = h * β y * h⁻¹) ∧
      (∀ q ∈ B, q.1.2 = 1 → (∃ h : F, ∀ y : F, q.1.1 y = h * y * h⁻¹) → q = 1) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[l]ˣ) (ρ : G → MulAut F)
        (ρ₁ : G → ScalarAutGroup l F), Continuous χ → IsCuspScalingOuterAction l χ b ρ → (∀ σ : G, ρ₁ σ ∈ B ∧ (ρ₁ σ).1.2 = χ σ ∧
          ∃ h : F, ∀ y : F, (ρ₁ σ).1.1 y = h * ρ σ y * h⁻¹) → Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2
def Fr_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (α β : Fin 0 → F) (x : Fin (m + 1) → F),
    ProP l F → MarkSys l α β x → Fre l (fun i : Fin m => x i.castSucc)
def Hopf_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin r → F), Fre l b →
    (∀ H : Subgroup F, IsClosed (H : Set F) → (∀ i : Fin r, ∃ h ∈ H, IsConj h (b i)) → H = ⊤) ∧
    ∀ (F₀ : Type) [Group F₀] [TopologicalSpace F₀] [IsTopologicalGroup F₀] [CompactSpace F₀] [T2Space F₀]
    [TotallyDisconnectedSpace F₀] (r₀ : ℕ) (b₀ : Fin r₀ → F₀) (q : F₀ →* F), Fre l b₀ → r₀ ≤ r →
      Continuous q → Function.Surjective q → Function.Injective q
def Quo_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E), Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    ∃ (_ : (ProLResidual l pr.ker).Normal) (_ : T2Space (E ⧸ ProLResidual l pr.ker)) (_ : TotallyDisconnectedSpace (E ⧸ ProLResidual l pr.ker))
      (pr₁ : E ⧸ ProLResidual l pr.ker →* AbsGaloisGroup₂ k) (z : Fin (m + 2) → pr₁.ker), (∀ e : E, pr₁ (e : E ⧸ ProLResidual l pr.ker) = pr e) ∧
      (∀ c : Fin (m + 2), (z c : E ⧸ ProLResidual l pr.ker) = (x c.castSucc : E ⧸ ProLResidual l pr.ker)) ∧
      IsMarkedExtension₂ l (chi l k) pr₁ z ∧ Fre l z

def IsMarkedMap {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {n : ℕ}
    (z : Fin n → pr.ker) (K : Type) [Field K] (y : Fin n → K) {Ω : Type} [Field Ω] [Algebra K Ω]
    [Algebra (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E) : Prop :=
  Continuous π ∧ (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) ∧
  (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Out K y γ → π γ = 1) ∧
  ∀ c : Fin n, ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : pr.ker), Can K (fun M : ℕ+ => ι (ε M)) (algebraMap K Ω (y c)) ν ∧
    π ν = ((f * z c * f⁻¹ : pr.ker) : E)
end
noncomputable section
def Can_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ζ : ℕ+ → Ω) (a : K),
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    (∃ ν : Ω ≃ₐ[RatFunc K] Ω, Can K ζ (algebraMap K Ω a) ν) ∧
    ∀ ν ν' : Ω ≃ₐ[RatFunc K] Ω, Can K ζ (algebraMap K Ω a) ν → Can K ζ (algebraMap K Ω a) ν' →
      ∃ g ∈ Geo K Ω, ν' = g * ν * g⁻¹
def ConstantExtensionAffine : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (K : Type) [Field K] [Algebra k K] (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω']
    [IsAlgClosure (RatFunc K) Ω'] (ι' : Kb k →+* Ω')
    (E : Type) [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ) (z : Fin (m + 2) → pr.ker)
    (p : Fin (m + 2) → k) (y : Fin (m + 2) → K) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), Eps ε → IsEmbeddingOverBase k ι → IsEmbeddingOverBase K ι' →
    Function.Injective y → (∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (p j)) → IsMarkedMap pr ε z k p ι π →
    ∃ π' : (Ω' ≃ₐ[RatFunc K] Ω') →* E, IsMarkedMap pr ε z K y ι' π'
def Dcp_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (K : Type) [Field K] [Algebra k K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase K ι → ∀ σ ∈ EmbeddingDecompositionGroup K ι,
    ∃ γ : Ω ≃ₐ[RatFunc K] Ω, ∀ s : Kb k, ι (σ s) = γ (ι s)
variable (l : ℕ) [Fact l.Prime]
def Ker_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (y : Fin n → K) (b : Fin n → F) (π : Geo K Ω →* F),
    Function.Injective y → Fre l b → Continuous π → Function.Surjective π →
    (∀ γ : Geo K Ω, Out K y (γ : Ω ≃ₐ[RatFunc K] Ω) → π γ = 1) →
    ∀ γ : Geo K Ω, π γ = 1 ↔ InL l K y (γ : Ω ≃ₐ[RatFunc K] Ω)
def Ex_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω) (ε : ℕ+ → Kb k)
    (m : ℕ) (p : Fin (m + 2) → k), Eps ε → IsEmbeddingOverBase k ι → Function.Injective p →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k) (z : Fin (m + 2) → pr.ker)
      (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), IsMarkedExtension₂ l (chi l k) pr z ∧ Fre l z ∧ IsMarkedMap pr ε z k p ι π ∧ Function.Surjective π ∧
      ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k p γ
def Loc_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (K : Type) [Field K] [Algebra k K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (n : ℕ)
    (z : Fin n → pr.ker) (z' : Fin n → pr'.ker) (y : Fin n → K) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E)
    (π' : (Ω ≃ₐ[RatFunc K] Ω) →* E'), Eps ε → IsEmbeddingOverBase K ι → Continuous pr → Continuous pr' → Function.Injective y →
    Fre l z → Fre l z' → IsMarkedMap pr ε z K y ι π → IsMarkedMap pr' ε z' K y ι π' →
    ∃ θ : pr'.ker ≃* pr.ker, Iso (EmbeddingDecompositionGroup K ι) pr pr' z z' θ

end
end AbsoluteGrothendieck.GenusZeroProLGluing
