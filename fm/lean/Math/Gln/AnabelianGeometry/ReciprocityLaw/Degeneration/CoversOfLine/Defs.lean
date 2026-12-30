import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise

section
variable (q : ℕ) [Fact q.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω]

def Extends (V : ValuationSubring Ω) : Prop := ∀ c : PadicAlgCl q, algebraMap _ Ω c ∈ V ↔ ‖c‖ ≤ 1

structure IsGauss (t : Ω) (R : ValuationSubring Ω) : Prop where
  constants : Extends q R
  unit : ∀ c : PadicAlgCl q, ‖c‖ ≤ 1 → R.valuation (t - algebraMap _ Ω c) = 1

structure IsEnd (t : Ω) (V : ValuationSubring Ω) : Prop where
  constants : Extends q V
  lt_one : V.valuation t < 1
  lt : ∀ c : PadicAlgCl q, ‖c‖ < 1 → V.valuation (algebraMap _ Ω c) < V.valuation t

structure HasValue (t : Ω) (a : PadicAlgCl q) (W : ValuationSubring Ω) : Prop where
  isPlace : IsPlace (PadicAlgCl q) W
  lt_one : W.valuation (t - algebraMap _ Ω a) < 1

def IsBounded (t f : Ω) : Prop := ∀ V : ValuationSubring Ω, Extends q V → V.valuation t < 1 → f ∈ V

def SameCentre (t : Ω) (V V' : ValuationSubring Ω) : Prop :=
  ∀ f, IsBounded q t f → (V.valuation f < 1 ↔ V'.valuation f < 1)

structure IsTameCover {G : Type} [Group G] [TopologicalSpace G] [MulSemiringAction G Ω]
    (P : Subgroup G) (t : Ω) : Prop where
  isClosed : IsClosed (P : Set G)
  primeTo : IsPrimeTo q P
  smooth : ∀ z : Ω, IsOpen {g : G | g • z = z}
  faithful : ∀ g : G, (∀ z : Ω, g • z = z) → g = 1
  transcendental : Transcendental (PadicAlgCl q) t
  fixed : ∀ z : Ω, (∀ g ∈ P, g • z = z) ↔ z ∈ IntermediateField.adjoin (PadicAlgCl q) {t}

def IsUnramified {G : Type} [Group G] [MulSemiringAction G Ω] (P : Subgroup G) (t : Ω)
    (a : PadicAlgCl q) : Prop := ∀ W, HasValue q t a W → ∀ g ∈ P, g • W = W → g = 1

end

def MaximumPrinciple : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl q) Ω] (t f : Ω),
    Transcendental (PadicAlgCl q) t → Algebra.IsAlgebraic (IntermediateField.adjoin (PadicAlgCl q) {t}) Ω →
    (∀ R, IsGauss q t R → f ∈ R) → (∀ a W, ‖a‖ < 1 → HasValue q t a W → f ∈ W) → IsBounded q t f

def DiscCovers : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G Ω : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Field Ω] [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω]
    (P : Subgroup G) (t : Ω), IsTameCover q P t → (∀ a ≠ 0, ‖a‖ < 1 → IsUnramified q P t a) →
    (∀ V V', IsEnd q t V → IsEnd q t V' → SameCentre q t V V' → V = V') ∧
    ∀ W V₀, HasValue q t 0 W → V₀ ≤ W → Extends q V₀ →
      (∃ V, IsEnd q t V ∧ SameCentre q t V₀ V) ∧ ∀ g ∈ P, SameCentre q t V₀ (g • V₀) → g • W = W

def AnnulusCovers : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G Ω : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Field Ω] [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω]
    (P : Subgroup G) (t : Ω) (c : PadicAlgCl q), IsTameCover q P t → c ≠ 0 → ‖c‖ < 1 →
    (∀ a, ‖c‖ < ‖a‖ → ‖a‖ < 1 → IsUnramified q P t a) → ∀ V, IsEnd q t V →
    (∀ V', IsEnd q t V' → SameCentre q (t + algebraMap _ Ω c / t) V V' → V = V') ∧
    ∃ V', IsEnd q (algebraMap _ Ω c / t) V' ∧ SameCentre q (t + algebraMap _ Ω c / t) V V'

def Connectedness : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G Ω : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Field Ω] [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω]
    (P : Subgroup G) (t : Ω) (T Z : Set Ω) (O : OpenNormalSubgroup G) (φ : ValuationSubring Ω → Prop),
    IsTameCover q P t → T.Finite → t ∈ Z → (∀ s ∈ T, IsTameCover q P s) →
    (∀ z ∈ Z, Transcendental (PadicAlgCl q) z ∧ ∀ g ∈ P, g • z = z) →
    (∀ z ∈ Z, ∀ R, IsGauss q z R → ∃ s ∈ T, IsGauss q s R) →
    (∀ s ∈ T, ∀ R V, IsGauss q s R → V < R → Extends q V → ∃ z ∈ Z, IsEnd q z V) →
    (∀ z ∈ Z, ∀ W a, HasValue q t 0 W → ‖a‖ < 1 → HasValue q z a W → z = t) →
    (∀ g ∈ P, g ∈ O → ∀ R, φ R → φ (g • R)) →
    (∀ z ∈ Z, ∀ V V' R R', IsEnd q z V → IsEnd q z V' → SameCentre q z V V' →
      IsGauss q z R → IsGauss q z R' → V ≤ R → V' ≤ R' → φ R → φ R') →
    ∀ R R', IsGauss q t R → IsGauss q t R' → φ R → φ R'

def ResidueCovers : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G κ F B : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Field κ] [IsAlgClosed κ] [CharP κ q] [Field F] [Algebra κ F] [Finite B]
    (D : Subgroup G) [MulSemiringAction D F] (x : F) (W : B → ValuationSubring F),
    (∀ c : κ, ∃ n > 0, c ^ q ^ n = c) → IsClosed (D : Set G) → IsPrimeTo q D →
    (∀ z : F, IsOpen {d : D | d • z = z}) → (∀ d : D, (∀ z : F, d • z = z) → d = 1) →
    Transcendental κ x → (∀ z : F, (∀ d : D, d • z = z) ↔ z ∈ IntermediateField.adjoin κ {x}) →
    (∀ b, IsPlace κ (W b)) → (∀ b b' (d : D), d • W b = W b' → b = b') →
    (∀ V : ValuationSubring F, IsPlace κ V → (∃ (b : B) (d : D), d • W b = V) ∨
      ∀ d : D, d • V = V → d = 1) →
    IsCurveGroup D (fun b => (MulAction.stabilizer D (W b)).map D.subtype) (Nat.card B - 2) ∧
    ∀ (e : G) (φ : RingAut F) (Q : ℕ), 1 < Q → (∀ c, φ (algebraMap κ F c) = algebraMap κ F (c ^ Q)) →
      φ x = x → (∀ d : D, ∃ d' : D, (d' : G) = e * d * e⁻¹ ∧ ∀ z, φ (d • z) = d' • φ z) →
      ∀ U, IsOpenIn U D → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ f ∈ homs ℚ_[ℓ] U ∅,
        (∀ y, f (e * y * e⁻¹) = f y) → f = 0

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
