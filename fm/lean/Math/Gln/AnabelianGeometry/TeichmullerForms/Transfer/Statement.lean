import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter
open scoped Pointwise ENNReal

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra Qbar F]

structure PeriodMap where
  X : IntermediateField Qbar F
  t : Set F
  genus : ℕ
  ψ : ℚ_[p] → Qbar
  θ : (Fin genus ⊕ Fin genus → ℚ_[p]) → F
  ρ : (F ≃ₐ[X] F) →* Matrix (Fin genus ⊕ Fin genus) (Fin genus ⊕ Fin genus) ℤ_[p]
  fg : X.FG
  isGalois : IsGalois X F
  isLinearSystem : IsLinearSystem X t
  one_mem : 1 ∈ t
  subset_range : t ⊆ Set.range θ
  isAlgebraic : Algebra.IsAlgebraic (IntermediateField.adjoin Qbar t) F
  isThetaNull : ∀ (z : Point F) s, z.InChart t s → (∀ y, θ y / s ∈ z.ring) ∧
    ∀ ι : Qbar →+* ℂ, Siegel.IsThetaNull (ι ∘ ψ) fun y => ι (z (θ y / s))
  θ_mem : ∀ s ∈ t, ∀ y, θ y / s ∈ chart ⊤ t s
  isThetaFamily : ∀ s (hs : s ∈ t), Siegel.IsThetaFamily (R := chart ⊤ t s)
    (algebraMap Qbar _ ∘ ψ) fun y => ⟨θ y / s, θ_mem s hs y⟩
  smooth : ∀ s ∈ t, Algebra.Smooth Qbar (chart X t s)
  unramified : ∀ s ∈ t, Submodule.span (chart X t s)
    (KaehlerDifferential.D Qbar (chart X t s) '' {f | f.1 * s ∈ t}) = ⊤
  continuous : Continuous ρ
  isSimilitude : ∀ σ, Siegel.IsSimilitude 1 (ρ σ)
  congruent : ∀ σ i j, (p : ℤ_[p]) ^ 2 ∣ (ρ σ - 1) i j
  map_θ : ∀ σ y, σ (θ y) = θ (Siegel.act (ρ σ) y)

namespace PeriodMap
variable {p F} (A : PeriodMap p F)

def level (n : ℕ) : IntermediateField Qbar F :=
  .adjoin Qbar {f | ∀ σ, (∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j) → σ f = f}

def tower : IntermediateField Qbar F := ⨆ n, A.level n

def EvaluationsSpan : Prop :=
  ∃ a > 0, ∀ᶠ j in atTop, ∀ Λ : sections A.tower (A.t ^ (a * j)) →ₗ[Qbar] Qbar,
    FiniteHeight (A.t ^ (a * j)) Λ → ∃ (n : ℕ) (z : Fin n → Point F) (s : Fin n → F) (c : Fin n → Qbar),
      (∀ i, (z i).InChart A.t (s i)) ∧ ∀ f, Λ f = ∑ i, c i * z i (f.1 / s i ^ (a * j))

def LargeDerivatives : Prop :=
  ∃ (a N : ℕ) (c : ℝ), ∀ (n : ℕ) (v : AbsoluteValue Qbar ℝ), IsNonarchimedean v → v p = (p : ℝ)⁻¹ →
    ∃ f : Fin N → F, (∀ i, f i ∈ A.level n ∧ Dominated v (A.t ^ a) c (f i)) ∧
      ∀ (z : Point F) s, z.InChart A.t s → (∀ s' ∈ A.t, v (z (s' / s)) ≤ 1) →
        ∀ D : Derivation Qbar F F, (∀ h ∈ chart A.tower A.t s, D h ∈ chart A.tower A.t s) →
          ∀ s' ∈ A.t, ∃ i, p ^ n * v (z (D (s' / s))) ≤ c * v (z (D (f i / s ^ a)))

def Division : Prop :=
  ∀ a : ℕ, ∀ᶠ j in atTop, ∀ u : Set F, u ⊆ sections A.tower (A.t ^ a) →
    (∀ (z : Point F) s, z.InChart A.t s → ∃ f ∈ u, z (f / s ^ a) ≠ 0) →
      sections A.tower (A.t ^ (a + j)) = Submodule.span Qbar u * sections A.tower (A.t ^ j)

def SameRepresentation (z z' : Point F) : Prop :=
  ∃ s s' ρ, z.InChart A.t s ∧ z'.InChart A.t s' ∧
    Siegel.IsTateRepresentation (fun y => z (A.θ y / s)) ρ ∧
    Siegel.IsTateRepresentation (fun y => z' (A.θ y / s')) ρ

def FiniteClasses (U : Set (Point F)) : Prop :=
  ∀ z ∈ U, ∃ T : Finset (Point F), ∀ z' ∈ U, A.SameRepresentation z z' →
    ∃ x ∈ T, Point.SameCentre A.X A.t z' x

end PeriodMap

structure Tower extends PeriodMap p F where
  X₀ : Subfield F
  interior : Set (Point F)
  fg₀ : ∃ s : Finset F, X₀ = Subfield.closure s
  adjoin_eq : IntermediateField.adjoin Qbar (X₀ : Set F) = X
  subset₀ : t ⊆ X₀
  isGalois₀ : IsGalois X₀ F
  map_θ₀ : ∃ ρ₀ : (F ≃ₐ[X₀] F) →* Matrix (Fin genus ⊕ Fin genus) (Fin genus ⊕ Fin genus) ℤ_[p],
    Continuous ρ₀ ∧ ∀ σ y, σ (θ y) = θ (Siegel.act (ρ₀ σ) y)
  proP : ∀ f : F, ∃ n, (minpoly X f).natDegree = p ^ n
  interior_nonempty : interior.Nonempty
  isOpen : ∀ z ∈ interior, ∃ s, z.InChart t s ∧ ∃ h ∈ chart X t s, z h ≠ 0 ∧
    ∀ z' : Point F, z'.InChart t s → z' h ≠ 0 → z' ∈ interior
  free : ∀ z ∈ interior, ∀ σ : F ≃ₐ[X] F, z.IsFixedBy ⊤ t σ → σ = 1
  ramified : ∀ z ∉ interior, {σ : F ≃ₐ[X] F | z.IsFixedBy ⊤ t σ}.Infinite
  cofinal : ∀ S : Finset F, ∃ A : PeriodMap p F, (S : Set F) ⊆ A.X ∧
    ∀ z : Point F, z.stalk A.X A.t = z.stalk A.X t
  rigid : ∀ z ∈ interior, ∀ z' ∈ interior, Point.Equivalent X₀ ⊤ t z z' → Point.SameCentre ⊤ t z z'
  finiteClasses : toPeriodMap.FiniteClasses interior

variable {p F} in
structure Description (T : Tower p F) {g : ℕ} {P : ProfiniteGrp.{0}} (S : Set (MarkedCurve g P)) where
  components : Profinite.{0}
  component : S → components
  point : S → Point F
  coordinates : Coordinates F (3 * g - 3)
  x_mem : ∀ i, coordinates.x i ∈ T.X
  point_mem : ∀ X, point X ∈ T.interior
  surjective : ∀ c, ∀ z ∈ T.interior, ∃ X, component X = c ∧ Point.SameCentre ⊤ T.t (point X) z
  injective : ∀ X Y, component X = component Y → Point.SameCentre ⊤ T.t (point X) (point Y) →
    X.1.Isomorphic Y.1
  forms : ∀ j : ℕ, ∀ᶠ k in atTop, ∃ e : Set F, IsFree T.X T.t e ∧
    ∃ Φ : LocallyConstant components (coordinates.topForms (e * T.t ^ j)) →ₗ[Qbar] cuspForms g P k,
      (∀ f, ∀ X ∉ S, (Φ f).1 X = 0) ∧ (∀ f' ∈ cuspForms g P k, ∃ f, ∀ X ∈ S, (Φ f).1 X = f' X) ∧
      ∀ (X : S) q, ∃ γ ∈ coordinates.topForms (e * T.t ^ j), γ ≠ 0 ∧ ∀ f,
        (f (component X)).1 / γ ∈ (point X).ring ∧ (Φ f).1 X.1 q = point X ((f (component X)).1 / γ)

def FormsAreBounded (g : ℕ) (P : ProfiniteGrp.{0}) : Prop :=
  ∀ᶠ k in atTop, ∀ f ∈ cuspForms g P k, ∃ (c : ℝ) (S : Finset ℕ),
    (∀ ι : Qbar →+* ℂ, supNorm ι f ≤ .ofReal c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), supNorm ι f ≤ .ofReal (if ℓ ∈ S then c else 1)

structure SiegelInputs : Prop where
  transformation : ∀ n, Siegel.Transformation p (Fin n)
  uniqueness : ∀ n, Siegel.Uniqueness p (Fin n)
  continuity : ∀ n, Siegel.Continuity p (Fin n)
  faltings : ∀ n, Siegel.Faltings p (Fin n) (Fin n)
  evaluationsSpan : ∀ A : PeriodMap p F, A.EvaluationsSpan
  largeDerivatives : ∀ A : PeriodMap p F, A.LargeDerivatives

def TransferTheorem : Prop :=
  ∀ (g : ℕ) (P : ProfiniteGrp.{0}) (I : Type) [Finite I] (part : MarkedCurve g P → I), 2 ≤ g →
    FormsAreBounded g P → (∀ i, ∃ (F : Type) (_ : Field F) (_ : Algebra Qbar F) (T : Tower p F),
      SiegelInputs p F ∧ Nonempty (Description T {X | part X = i})) →
    ∀ᶠ k in atTop, Rigidity.EvaluationsSpan g P k

end MainClauses.AnabelianReciprocity.Forms.Transfer
