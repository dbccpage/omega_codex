import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Dcl Full uu)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def ScalarAutFiltration : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin r → F), Fre l b →
    ∃ (J : ℕ → Subgroup (ScalarAutGroup l F)) (I : ℕ → Type) (φ : ∀ m : ℕ, I m → ScalarAutGroup l F → ℤ_[l]), Filt l (wS l F) J I φ ∧
      ∀ (X : Type) [TopologicalSpace X] (c : X → ScalarAutGroup l F), (∀ y : F, Continuous fun s : X => (c s).1.1 y) →
        ∀ (m : ℕ) (i : I m), Continuous fun s : X => φ m i (c s)
def FreeGroupLocalToGlobal : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[l]ˣ)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (b : Fin (r + 2) → F) (ρ ρ' : G → MulAut F)
    (G' : Subgroup G) (𝒟 : Set (Subgroup G)), Continuous χ → Fre l b → IsCuspScalingOuterAction l χ b ρ → IsCuspScalingOuterAction l χ b ρ' → Cov l χ G' 𝒟 →
    (∀ D ∈ 𝒟, ∃ a : MulAut F, A1 b a ∧ Cnj D a ρ ρ') →
    ∀ D ∈ 𝒟, ∀ a : MulAut F, A1 b a → Cnj D a ρ ρ' → Cnj ⊤ a ρ ρ' ∧
      ∀ a' : MulAut F, A1 b a' → Cnj D a' ρ ρ' → ∃ u : F, ∀ y : F, a' y = u * a y * u⁻¹
def GenusZeroProLTheorem : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[l]ˣ)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F) (ρ ρ' : G → MulAut F)
    (G' : Subgroup G) (𝒟 : Set (Subgroup G)), Continuous χ → ProP l F → MarkSys l α β x → IsCuspScalingOuterAction l χ x ρ → IsCuspScalingOuterAction l χ x ρ' → Cov l χ G' 𝒟 →
    (∀ D ∈ 𝒟, ∃ a : MulAut F, A1 x a ∧ Cnj D a ρ ρ') →
    ∃ a : MulAut F, A1 x a ∧ Cnj ⊤ a ρ ρ' ∧
      ∀ a' : MulAut F, A1 x a' → Cnj ⊤ a' ρ ρ' → ∃ u : F, ∀ y : F, a' y = u * a y * u⁻¹
omit [Fact l.Prime] in
def ExtensionStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    (pr : E →* G) (pr' : E' →* G) (θ : pr'.ker ≃* pr.ker), Continuous pr → Continuous pr' →
    Function.Surjective pr' → Continuous θ → Subgroup.center pr.ker = ⊥ → Eqv ⊤ pr pr' θ →
    ∃! Φ : E' ≃* E, Continuous Φ ∧ (∀ e' : E', pr (Φ e') = pr' e') ∧ ∀ f : pr'.ker, Φ (f : E') = (θ f : E)
def AuxiliaryStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (χ : G →* ℤ_[l]ˣ)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* G) (pr' : E' →* G) (n r : ℕ)
    (x : Fin n → pr.ker) (x' : Fin n → pr'.ker) (j : Fin (r + 2) → Fin n) (G' : Subgroup G) (𝒟 : Set (Subgroup G)),
    Continuous χ → Fre l (fun i : Fin (r + 2) => x (j i)) → IsMarkedExtension₂ l χ pr x → IsMarkedExtension₂ l χ pr' x' → Cov l χ G' 𝒟 →
    (∀ D ∈ 𝒟, ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' x x' θ) →
    ∃ Φ : E' ≃* E, IsMarkedExtensionIso pr pr' x x' Φ ∧
      ∀ Φ' : E' ≃* E, IsMarkedExtensionIso pr pr' x x' Φ' → ∃ g ∈ pr.ker, ∀ e' : E', Φ' e' = g * Φ e' * g⁻¹
def DecompositionGroupsDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (P : Set (HeightOneSpectrum (𝓞 k)))
    (D : HeightOneSpectrum (𝓞 k) → Subgroup (AbsGaloisGroup₂ k)), NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ)))
      (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω), Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D v = EmbeddingDecompositionGroup K ι) →
    Continuous (chi l k) ∧
      Cov l (chi l k) ⊤ {H : Subgroup (AbsGaloisGroup₂ k) | ∃ v ∈ P, (l : 𝓞 k) ∉ v.asIdeal ∧ H = D v}
end
noncomputable section
def ProLLineOfDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))) (p : Fin (m + 2) → k),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ y : Fin (m + 2) → v.adicCompletion k, Function.Injective y ∧ Full pr ε x (v.adicCompletion k) y ∧
      ∀ j : Fin (m + 2), uu y 0 j = algebraMap k (v.adicCompletion k) (p j)) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsProLLineGroup l pr ε x p ι
def GlobalLineOfDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k))) (d : Fin (m + 2) → Fin (m + 2) → Hat k),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ y : Fin (m + 2) → v.adicCompletion k, Function.Injective y ∧ Full pr ε x (v.adicCompletion k) y) →
    ∃ p : Fin (m + 2) → k, p 0 = 0 ∧ p 1 = 1 ∧ Function.Injective p ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = p j - p i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsProLLineGroup l pr ε x p ι

end
end AbsoluteGrothendieck.GenusZeroProLGluing
