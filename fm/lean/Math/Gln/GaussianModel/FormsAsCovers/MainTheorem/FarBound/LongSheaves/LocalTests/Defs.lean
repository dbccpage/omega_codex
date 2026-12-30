import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.EulerCharacteristicNorm

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Filter Transport
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Near.Copy (whole)
open Real (exp)

variable {P : Type} [Divisors P] (d : ℕ) [NeZero d]

def HasLimitingNorm (U Z : P → ℝ) (s : Set (P → ℝ)) (θ : ℕ → Tests.Poly P) (a b : ℝ) : Prop := ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - U ∈ T.Nef →
  ∀ N ≥ (1 : ℝ), T.H - N • Z ∈ T.Nef → ∀ ε > 0, ∀ᶠ j in atTop, Acts (fun M => ∀ C ∈ s, T.LiesOn C M) (a / N + b + ε) (θ j)

variable (P) in
structure Band where
  (a z V U Z : P → ℝ)
  graph : P → ℂ
  B : ℝ
  one_le : 1 ≤ B
  unit : a ∈ units P
  eq : a ⊔ 0 = z
  concave : IsConvex (-V)
  convex : IsConvex U ∧ IsConvex Z

namespace Band
variable (b : Band P)

def sector (β : ℂ) (w : ℝ) (l : ℕ) : Set P := {p | ‖b.graph p - β‖ ≤ w ∧ l * b.z p < b.V p}

structure Good (β : ℂ) (w : ℝ) (l : ℕ) : Prop where
  mem : ‖β‖ ∈ Set.Icc 4⁻¹ 4
  nonneg : 0 ≤ w
  deep : 4 ≤ l
  small : b.B * (w + exp (-l / 4)) ≤ 1

structure Holds (Ω : Set P) (C : P → ℝ) : Prop where
  concave : IsConvex (-C)
  on ⦃p⦄ : 0 < C p → C p ≤ b.z p ∧ p ∈ Ω

def depths : Set (P → ℝ) := .range fun l : ℕ => b.V - (l : ℝ) • b.z

end Band

structure LinePolynomialData (b : Band P) where
  υ : P → ℝ
  θ : ℕ → Tests.Poly P
  ξ : ℂ → ℕ → Tests.Poly P
  unit : υ ∈ units P
  long : IsConvex (b.Z - υ ⊔ 0)
  exact : HasLimitingNorm d b.U b.Z ∅ θ b.B 0
  flat ⦃l : ℕ⦄ ⦃C⦄ : 1 ≤ l → b.Holds {p | b.z p < υ p ∧ υ p < b.V p - b.z p ∧ l * b.z p < b.V p} C → HasLimitingNorm d b.U b.Z {C} θ (b.B * exp (-l / 4)) 0
  small ⦃β w l C⦄ : b.Good β w l → b.Holds (b.sector β w l) C → HasLimitingNorm d b.U b.Z {C} (ξ β) (b.B * (w + exp (-l / 4))) 0
  line ⦃β w l C⦄ : b.Good β w l → b.Holds {p ∈ b.sector β w l | υ p < 3 * b.z p} C →
    HasLimitingNorm d b.U (υ ⊔ 0) {C} (θ + ξ β) b.B 0 ∧ ∀ ε > 0, ∃ π, HasLimitingNorm d b.U 0 {C} (fun j => (θ + ξ β) j - π) 0 ε

def product (H : (convex P).Convex) {ι : Type} (k : List ι) (θ : ι → ℕ → Tests.Poly P) : Test H :=
  .proj 0 ∘ₗ (k.map fun i => Layers.limit H (Tests.Cox.const d 0) (θ i)).prod

end FormsAsCovers.Summit.Far.Scales
