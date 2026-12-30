import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Defs
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Weight
import Gln.ForMathlib.Circuit.Local

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

def constantString {n : ℕ} : Bool ↪ Bits (n + 1) := ⟨fun b _ => b, fun _ _ eq => congrFun eq 0⟩

abbrev PeriodicEdge (k ρ : ℕ) := Node k × Fin ρ ⊕ Node k × Node k

abbrev PeriodicLetter (k ρ n : ℕ) := Dart (PeriodicEdge k ρ) × Bits (n + 1)

abbrev PeriodicEdge.translate {k ρ : ℕ} (j : Node k) : PeriodicEdge k ρ → PeriodicEdge k ρ :=
  Sum.map (Prod.map (· + j) id) (Prod.map (· + j) id)

abbrev TileRow (k ρ n c : ℕ) := ShortList (PeriodicLetter k ρ n) × TermCode k c

abbrev PeriodicVertexModel (k ρ n c : ℕ) := Node n → Option (TileRow k ρ n c)

variable {k ρ n c : ℕ}

abbrev TileRow.lettersAt (r : TileRow k ρ n c) (j : Node k) : ShortList (PeriodicLetter k ρ n) :=
  r.1.map (.map (.map (PeriodicEdge.translate j) id) id)

namespace PeriodicVertexModel
variable (𝒬 : PeriodicVertexModel k ρ n c)

abbrev Site := {s : Node k × Node n // (𝒬 s.2).isSome}

noncomputable abbrev tile (τ : Node n) : TileRow k ρ n c := (𝒬 τ).getD (Classical.arbitrary _)

noncomputable abbrev vertexModel : VertexModel (PeriodicEdge k ρ) (Bits (n + 1)) where
  Site := 𝒬.Site
  lettersAt s := (𝒬.tile s.val.2).lettersAt s.val.1
  lettersAt_ne_nil _ := ShortList.ne_nil _

variable (cap : Exponent c)

noncomputable abbrev weight (K : Finset 𝒬.Site) : UnitAddCircle :=
  TermCode.read cap (∑ s ∈ K, (𝒬.tile s.val.2).2)

noncomputable def valueModOne (x : Node k × Fin ρ → Bool) : UnitAddCircle :=
  ∑ K ∈ 𝒬.vertexModel.configurations (legLetters (constantString ∘ x)), 𝒬.weight cap K

structure IsSurface (v : ℕ) : Prop where
  formsMaps : FormsMaps 𝒬.vertexModel.darts (2 ^ k * (ρ + 1))
  capped (K) : 2 ^ k * v < #K → 𝒬.weight cap K = 0

end PeriodicVertexModel

open Classical in
def IsLocalValue {α : Type} [HasCode α] (ℓ : ℕ) (σ : GrowthScale) (w : ℕ)
    (Φ : (Node k → α) → UnitAddCircle) : Prop :=
  ∃ (Ω : Type) (_ : HasCode Ω) (_ : Fintype Ω) (T : _) (a : Node k × Ω → Fin (σ 70 + 1)),
    size Ω ≤ σ 900 ∧ IsLocal ℓ σ 1000 w (σ 39) T ∧ (∀ i, HasCircuitOfLevel ℓ σ 1000 (a · = i)) ∧
      ∀ x, Φ x = (∑ ω with ∀ j, T (Function.prod x ω) j, ∏ j, ((-2) ^ (a (j, ω j)).1)⁻¹ : ℝ)

structure DiscModel (e t c : ℕ) where
  Name : Type
  [fintypeName : Fintype Name]
  vertexModel : VertexModel (Fin (e + 1) ⊕ Name) (Bits (t ^ 4 + 1))
  exponent : vertexModel.Site → Exponent c
  abs_le (s i) : |exponent s i| ≤ (2 ^ t : ℕ)
  one_le (s) : 1 ≤ exponent s 1
  formsDiscs : FormsDiscs vertexModel.darts
  length_le (s) : (vertexModel.lettersAt s).length ≤ 4
  card_edge : e + 1 + card Name ≤ 2 ^ t
  card_site : card vertexModel.Site ≤ 2 ^ (t ^ 4 / 32)

attribute [instance] DiscModel.fintypeName

namespace DiscModel

variable {e t : ℕ} (𝒟 : DiscModel e t c)

noncomputable abbrev table (s : 𝒟.vertexModel.Site) : Weight c := term (𝒟.exponent s)

noncomputable abbrev configurations (x : Bits (e + 1)) :=
  𝒟.vertexModel.configurations (legLetters (constantString ∘ x))

noncomputable abbrev value (x : Bits (e + 1)) :=
  𝒟.vertexModel.partitionFunction 𝒟.table (legLetters (constantString ∘ x))

theorem card_le_sum_exponent {J : Type} (K : Finset J) (site : J → 𝒟.vertexModel.Site) :
    #K ≤ (∑ j ∈ K, 𝒟.exponent (site j)) 1 := by
  grw [Finset.sum_apply, ← 𝒟.one_le]
  simp

noncomputable def valueModOne {I : Type} [Fintype I] (𝒟 : DiscModel e t (c + 1)) (cap : Fin c → ℤ)
    (V : ℕ) (x : I → Bits (e + 1)) : UnitAddCircle :=
  Weight.read (vecCons (t ^ 4 * V : ℕ) (vecCons V cap)) (∏ i, 𝒟.value (x i))

end DiscModel

def ReducesVertices (g t₀ t : ℕ) : Prop :=
  ∀ V : ℕ, ∃ c < t, ∃ cap, ∀ (I : Type) [Fintype I] {e : ℕ} (𝒟₀ : DiscModel e t₀ 1),
    4 * (card I * (e + 1)) < V → ∃ 𝒟 : DiscModel e t (c + 1), ∀ x : I → _,
      ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (g * V) x‖ ≤ 2 * (2 ^ card I / 2 ^ V)

end PlaneNet

