import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Matrix Metric Family ProP.Count
open scoped Kronecker

structure Covering (D : ℕ) (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] where
  punctures : Finset ℂ
  card_le : punctures.card ≤ D
  norm_le : ∀ a ∈ punctures, ‖a‖ ≤ 2 ^ D
  le_norm_sub : ∀ a ∈ punctures, ∀ b ∈ punctures, a ≠ b → (2 ^ D : ℝ)⁻¹ ≤ ‖a - b‖
  proj : X → {z : ℂ // z ∉ punctures}
  isCoveringMap : IsCoveringMap proj
  connectedSpace : ConnectedSpace X
  continuous_smul : ∀ γ : Γ, Continuous fun x : X => γ • x
  proj_smul : ∀ (γ : Γ) x, proj (γ • x) = proj x
  exists_finset : ∀ z, ∃ F : Finset X, F.card ≤ D ∧ ∀ x, proj x = z → ∃ γ : Γ, γ • x ∈ F

namespace Covering
variable {D : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] (W : Covering D Γ X)

def IsDisc (z : ℂ) (R : ℝ) (s : ℂ → X) : Prop :=
  0 < R ∧ ContinuousOn s (ball z R) ∧ ∀ w ∈ ball z R, (W.proj (s w)).val = w

def thick : Set X :=
  {x | ‖(W.proj x).val‖ ≤ 2 ^ (D + 2) ∧
    ∀ a ∈ W.punctures, (2 ^ (D + 2) : ℝ)⁻¹ ≤ ‖(W.proj x).val - a‖}

end Covering

structure IsAlmostSuperharmonic (L δ : ℝ) (u : ℂ → ℝ) (z : ℂ) (R : ℝ) : Prop where
  abs_log_sub_le : ∀ w ∈ closedBall z (R / 2), |Real.log (u w) - Real.log (u z)| ≤ L * ‖w - z‖ / R
  circleAverage_le : Real.circleAverage u z (R / 2) ≤ (1 + δ) * u z

def ThickPartConnected : Prop :=
  ∀ (D : ℕ) (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] (W : Covering D Γ X),
    IsConnected W.thick

def HarnackInequality : Prop :=
  ∀ L : ℝ, ∃ C : ℕ, ∀ (D : ℕ) (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (W : Covering D Γ X) (u : X → ℝ), 2 ≤ D → (∀ x, 0 < u x) → (∀ (γ : Γ) x, u (γ • x) = u x) →
    (∀ z R s, W.IsDisc z R s → IsAlmostSuperharmonic L ((D : ℝ) ^ C)⁻¹ (u ∘ s) z R) →
    ∀ x ∈ W.thick, ∀ y ∈ W.thick, u x ≤ (1 + (D : ℝ)⁻¹) * u y

variable {g n : ℕ}

def hodgeForm (Ω : Mat g ℂ) : Mat (g + g) ℝ :=
  ((periods Ω)ᴴ * ((Ω.map Complex.im)⁻¹).map Complex.ofReal * periods Ω).map Complex.re

def HodgeFormLaws : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω → (hodgeForm Ω).PosDef ∧
    hodgeForm Ω * riemannForm ℝ g * hodgeForm Ω = riemannForm ℝ g ∧ ∀ Ω', IsPeriodMatrix Ω' →
    (hodgeForm Ω = hodgeForm Ω' → Ω = Ω') ∧
    ∀ γ : Mat (g + g) ℤ, γᵀ * riemannForm ℤ g * γ = riemannForm ℤ g → IsHom Ω Ω' γ →
      (γ.map (Int.cast : ℤ → ℝ))ᵀ * hodgeForm Ω' * γ.map (Int.cast : ℤ → ℝ) = hodgeForm Ω

def GramSuperharmonic : Prop :=
  ∀ (g : ℕ) (J : Type) [Fintype J] [DecidableEq J], ∃ ε L : ℝ, 0 < ε ∧
    ∀ (z : ℂ) (R : ℝ) (Ω : ℂ → J → Mat g ℂ) (r : ℕ)
      (M : Matrix ((Fin (g + g) × Fin (g + g)) × J) (Fin r) ℝ), 0 < R →
      (∀ w ∈ ball z R, ∀ j, IsPeriodMatrix (Ω w j)) →
      (∀ j a b, DifferentiableOn ℂ (fun w => Ω w j a b) (ball z R)) → Function.Injective M.mulVec →
      IsAlmostSuperharmonic L 0 (fun w =>
        (Mᵀ * blockDiagonal (fun j => hodgeForm (Ω w j) ⊗ₖ hodgeForm (Ω w j)) * M).det ^ (-ε)) z R

structure Variation (D : ℕ) (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (X : Type)
    [TopologicalSpace X] [MulAction Γ X] extends Covering D Γ X where
  period : X → Fin n → Mat g ℂ
  isPeriodMatrix : ∀ x i, IsPeriodMatrix (period x i)
  differentiableOn : ∀ z R s, toCovering.IsDisc z R s → ∀ i a b,
    DifferentiableOn ℂ (fun w => period (s w) i a b) (ball z R)
  symplectic : ∀ γ ∈ Γ, ∀ i, (γ i).valᵀ * riemannForm ℤ g * (γ i).val = riemannForm ℤ g
  isHom : ∀ (γ : Γ) x i, IsHom (period x i) (period (γ • x) i) (γ.val i).val

def adjointTrace (γ : Fin n → GL (Fin (g + g)) ℤ) : ℤ := ∑ i, (γ i).val.trace * (γ i)⁻¹.val.trace

def KillsDiscriminant (b : ℕ) (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) : Prop :=
  ∃ c : Γ × Γ →₀ ℤ, ∀ γ ∈ Γ, ∀ γ' ∈ Γ, b * adjointTrace (γ * γ') =
    c.sum fun α k => k * adjointTrace (γ * α.1.val) * adjointTrace (α.2.val * γ')

def DiscriminantBound : Prop :=
  ∀ g n : ℕ, ∃ C : ℕ, ∀ (D : ℕ) (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (X : Type)
    [TopologicalSpace X] [MulAction Γ X], Variation D Γ X → 2 ≤ D →
    ∃ b, 0 < b ∧ b ≤ D ^ C ∧ KillsDiscriminant b Γ

def Rigidity : Prop :=
  ∀ (g n D : ℕ) (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (X : Type) [TopologicalSpace X]
    [MulAction Γ X] (V : Variation D Γ X) (x : X) (i : Fin n),
    (∀ γ ∈ Γ, IsHom (V.period x i) (V.period x i) (γ i).val) → ∀ y, V.period y i = V.period x i

end MainClauses.AnabelianReciprocity.ProP.Index
