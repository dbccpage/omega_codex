import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.LimitCocycleStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.Statement

open Matrix

namespace PadicSections
namespace B

def PureGroupHypothesis (p : ℕ) [Fact p.Prime] (g : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    (x : Fin g × Bool → F) (Γ : Type) [Group Γ] (α : Γ →* MulAut F) : Prop :=
  ∃ (ab : F → (Fin g × Bool → ℤ_[p])) (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (e : Fin 3 → (Fin g × Bool → ℤ_[p])) (j : ℕ) (h : Fin 2 → Γ)
    (A : Fin 2 → Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) ∧
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) ∧
    (∀ k, ∃ M, ρ (h k) = 1 + (p : ℤ_[p]) • M) ∧
    (∀ k n, 1 ≤ n → ∃ M, ρ (h k ^ p ^ n) = 1 + (p : ℤ_[p]) ^ n • A k + (p : ℤ_[p]) ^ (2 * n) • M) ∧
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), A 0 *ᵥ u = 0 → u = 0) ∧
    (∃ u ∈ Submodule.span ℤ_[p] (Set.range e),
      LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u]) ∧
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), ∃ γ : Γ, ∃ t : F, ab t = (p : ℤ_[p]) ^ j • u ∧
      ∀ f, (t * f * t⁻¹)⁻¹ * α γ f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F))

def PureGroupConclusion (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] (Γ : Type) [Group Γ]
    (α : Γ →* MulAut F) : Prop :=
  ∃ (G : Subgroup Γ) (F₀ V : Subgroup F) (r : ℕ),
    F₀.Normal ∧ IsOpen (F₀ : Set F) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ f ∈ F₀, φ f ∈ F₀) ∧ V.Normal ∧ IsOpen (V : Set F) ∧
    (∀ γ : Γ, (∀ f, f⁻¹ * α γ f ∈ V) → γ ∈ G) ∧
    ∀ c : G → F, IsCocycle (α.comp G.subtype) c → (∀ γ, c γ ∈ F₀) →
      (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
        Covers (α.comp G.subtype) c (p ^ r) U) →
      ∃ f, ∀ γ, tw (α.comp G.subtype) c f γ = 1

theorem pureGroupConclusion_of_pureGroupHypothesis (hT : ThmCPure) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ)
    (hg : 4 ≤ g) (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F)
    (hx : IsPresented p F x {surfaceWord g}) (Γ : Type) [Group Γ] (α : Γ →* MulAut F)
    (hα : ∀ γ, Continuous (α γ)) (hK : PureGroupHypothesis p g F x Γ α) : PureGroupConclusion p F Γ α := by
  obtain ⟨ab, ρ, e, j, h, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK
  exact hT p hp g hg F x hx Γ α hα ab h1 h2 h3 ρ h4 e h5 j h A h6 h7 h8 h9 h10

abbrev AbsGaloisGroup (k : Type) [Field k] : Type := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

def ActsAsResiduePower {A Ω : Type} [Field A] [NormedField Ω] (q : ℕ) (j : A →+* Ω) (σ : A → A) : Prop :=
  ∀ c : A, ‖j c‖ ≤ 1 → ‖j (σ c - c ^ q)‖ < 1

def InertiaElementsOver₂ (k : Type) [Field k] (T : Set ℕ) : Set (AbsGaloisGroup k) :=
  {σ | ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure k →+* PadicAlgCl p), p ∈ T ∧
    ActsAsResiduePower 1 j σ}

def HermiteOpenSubgroupFiniteness : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset ℕ) (B : ℕ),
  ∃ W0 : Subgroup (AbsGaloisGroup k), W0.Normal ∧ IsOpen (W0 : Set (AbsGaloisGroup k)) ∧
    InertiaElementsOver₂ k {p | p ∉ S} ⊆ W0 ∧ ∀ W : Subgroup (AbsGaloisGroup k), IsOpen (W : Set (AbsGaloisGroup k)) →
      W.index ≤ B → InertiaElementsOver₂ k {p | p ∉ S} ⊆ W → W0 ≤ W

def FrobeniusElementsDensity : Prop := ∀ (k : Type) [Field k] [NumberField k] (W U : Subgroup (AbsGaloisGroup k)),
  U.Normal → IsOpen (U : Set (AbsGaloisGroup k)) → U ≤ W → ∀ g ∈ W, ∀ N : ℕ,
  ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure k →+* PadicAlgCl p),
  ∃ σ ∈ W, N < p ∧ ActsAsResiduePower p j σ ∧ ∃ τ ∈ W, ∃ n : ℤ, g⁻¹ * (τ * σ ^ n * τ⁻¹) ∈ U

section Data
variable (k : Type) [Field k] (S : Finset ℕ) (F : Type) [Group F] [TopologicalSpace F]
  (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F)

def UnrStage : Prop := ∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, α σ = 1 ∧ ∀ i, c i σ = 1

def ContStage : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
  IsOpen {γ : AbsGaloisGroup k | ∀ f, f⁻¹ * α γ f ∈ V} ∧ ∀ i, IsOpen {γ : AbsGaloisGroup k | c i γ ∈ V}

def SpecStage (Y : Type) (pt : ℕ → Y) : Prop :=
  ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q) (σ : AbsGaloisGroup k),
    q ∉ S → ActsAsResiduePower q j σ → ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i',
      red (pt i) = red (pt i') → ∃ a, c i' σ = a⁻¹ * c i σ * α σ a

def KummerTwistedSectionsFinitelyManyPoints : Prop := ∀ G : Subgroup (AbsGaloisGroup k), IsOpen (G : Set (AbsGaloisGroup k)) → ∀ i,
  {i' | ∃ f, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f}.Finite

end Data

def SectionsUnramifiedLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 4 ≤ g →
  ∀ (k : Type) [Field k] [NumberField k] (S : Finset ℕ), p ∈ S →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (α : AbsGaloisGroup k →* MulAut F), (∀ γ, Continuous (α γ)) →
  ∀ (Y : Type) (pt : ℕ → Y), Function.Injective pt →
  ∀ c : ℕ → AbsGaloisGroup k → F, (∀ i, IsCocycle α (c i)) →
    UnrStage k S F α c → ContStage k F α c → SpecStage k S F α c Y pt → KummerTwistedSectionsFinitelyManyPoints k F α c →
  ∃ (c₀ : AbsGaloisGroup k → F) (α' : AbsGaloisGroup k →* MulAut F) (φ : ℕ → ℕ),
    IsCocycle α c₀ ∧ IsConjugatedByCocycle α α' c₀ ∧ StrictMono φ ∧
    (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) ∧
    (∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) ∧
    ¬ PureGroupHypothesis p g F x (AbsGaloisGroup k) α'

def SectionsUnramifiedLimitOfParts : Prop :=
  ThmCPure → CocycleDiagonalLimit.{0, 0} → TwistClassClosed.{0, 0} → HermiteOpenSubgroupFiniteness → FrobeniusElementsDensity → SectionsUnramifiedLimit

end B
end PadicSections
