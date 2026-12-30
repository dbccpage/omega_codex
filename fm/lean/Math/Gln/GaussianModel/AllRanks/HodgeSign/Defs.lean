import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section
namespace Grand.Sign
open Chow (of)
variable {E U : Type} [AddCommGroup E] [AddCommGroup U] {d : ℕ}

def poles (u : U) : Val U → ℝ := fun G => max (G u) 0

def fibre (u : U) : Chow U := of (poles u)

variable (E) in
def degree (d : ℕ) : Submodule ℝ (Chow E) := .span ℝ (.range fun D : Fin d → Val E → ℝ => ∏ i, of (D i))

structure IsEffective (D : Val U → ℝ) : Prop where
  toric : IsToric D
  nonneg : 0 ≤ D

variable (U) in
structure Model where
  num : Chow U →ₗ[ℝ] ℝ
  null : Ideal (Chow U)
  nullOn : (Val U → ℝ) → Ideal (Chow U)
  num_null {ζ} : ζ ∈ null → num ζ = 0
  null_le {D} : IsEffective D → null ≤ nullOn D
  empty : 1 ∈ nullOn 0
  mono {D D'} : IsEffective D → IsEffective D' → D ≤ D' → nullOn D' ≤ nullOn D
  union {D D' ζ} : IsEffective D → IsEffective D' → ζ ∈ nullOn D → ζ ∈ nullOn D' → ζ ∈ nullOn (D + D')
  mul {D ζ} : IsEffective D → ζ ∈ nullOn D → of D * ζ ∈ null
  mulOn {D D' ζ} : IsEffective D → IsEffective D' → ζ ∈ nullOn (D ⊓ D') → of D * ζ ∈ nullOn D'
  lefschetz {s : ℕ} (τ : Fin s → U) {ϖ : U} {D D' φ q} : IsEffective D → IsEffective D' → D + D' = poles ϖ →
    (∏ j, fibre (τ j)) * (fibre ϖ * φ) ∈ null → (∏ j, fibre (τ j)) * q ∈ nullOn (D ⊓ D') → num ((∏ j, fibre (τ j)) * (of D * q * φ)) = 0

def Model.Spans (M : Model U) (a b c : U) : Prop := 1 ∈ M.nullOn fun G => max (G c - max (G a) (G b)) 0

structure Power (Y : Numbers E d) (p r : ℕ) where
  U : Type
  [group : AddCommGroup U]
  model : Model U
  factor : Fin p → E →+ U
  y : Fin r → U
  g : Fin r → U
  line (j) : model.Spans 0 (y j) (g j) ∧ model.Spans 0 (g j) (y j) ∧ model.Spans (y j) (g j) 0
  top (i) {z} : z ∈ degree E d → Y.num z = 0 → Chow.map (factor i) z ∈ model.null
  num_ne {z} : z ∈ degree E d → Y.num z ≠ 0 → model.num ((∏ i, Chow.map (factor i) z) * ∏ j, fibre (y j)) ≠ 0

attribute [instance] Power.group

def HasPowers (Y : Numbers E d) : Prop :=
  ∀ s : Finset E, ∃ (E₀ : Type) (_ : AddCommGroup E₀) (f : E₀ →+ E) (g : E →+ E₀), (∀ φ ∈ s, f (g φ) = φ) ∧
    ∀ p r, 0 < p → Nonempty (Power (Y.comap f) p r)

def IsSteady [Module ℝ E] (Y : Numbers E d) : Prop :=
  ∀ (φ : E) (k : ℕ) (u : Fin k → E), ∃ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, Y.num (fibre (t • φ) * ∏ i, fibre (u i)) ≤ C

end Grand.Sign
