import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Steps

open Matrix Function Complex Module
open GaussianFoundations.Lie (IsLie Exp Ad diff)
open ModelCorollaries.Statement (Rep)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev RealCoordinateSpace₂ (r : ℕ) := Fin r → ℝ
abbrev RealWeightSpace (r : ℕ) := Dual ℝ (RealCoordinateSpace₂ r)
abbrev CompactLieAlgebra (G : Cpt) [IsLie G] := GaussianFoundations.Lie.Alg G
abbrev G0 (G : Cpt) : Subgroup G := .connectedComponentOfOne G

section
variable {d r l : ℕ} (T : RealCoordinateSpace₂ r → Mat d) (a : Fin l → RealWeightSpace r) (h : Fin l → RealCoordinateSpace₂ r) (e : Fin l → Mat d)
def Toral : Prop := IsLinearMap ℝ T ∧ ∀ Z, (T Z).IsHermitian ∧ ∀ Z', Commute (T Z) (T Z')
def sp (μ : RealWeightSpace r) : Submodule ℂ (Fin d → ℂ) := ⨅ Z, End.eigenspace (toLin' (T Z)) (μ Z : ℂ)
def HasWt (c : RealWeightSpace r) (x : Mat d) : Prop := ∀ Z, ⁅T Z, x⁆ = c Z • x
def cone : AddSubmonoid (RealWeightSpace r) := .closure (Set.range a)
def Ladder : Prop := Toral T ∧ (∀ i, HasWt T (a i) (e i)) ∧ ∀ i k, ⁅e i, (e k)ᴴ⁆ = if i = k then T (h i) else 0
def Normed : Prop := ∀ i Z, (T (h i) * T Z).trace = a i Z
def word (v : Fin d → ℂ) (w : List (Fin l)) : Fin d → ℂ := (w.map fun i => (e i)ᴴ).prod *ᵥ v
def gen (v : Fin d → ℂ) : Submodule ℂ (Fin d → ℂ) := .span ℂ (Set.range (word e v))
def High (μ : RealWeightSpace r) (v : Fin d → ℂ) : Prop := v ≠ 0 ∧ v ∈ sp T μ ∧ ∀ i, e i *ᵥ v = 0
def Peak (M : Mat d) (c : ℝ) (v : Fin d → ℂ) : Prop := v ≠ 0 ∧ M *ᵥ v = c • v ∧ ∀ (c' : ℝ) w, c ≤ c' → M *ᵥ w = c' • w → w ∈ ℂ ∙ v
def Cartan (L : LieSubalgebra ℂ (Mat d)) (H : RealCoordinateSpace₂ r) : Prop := Toral T ∧ Injective T ∧ (∀ Z, T Z ∈ L) ∧ (∀ x ∈ L, xᴴ ∈ L) ∧ ∀ x ∈ L, ⁅T H, x⁆ = 0 → x ∈ Submodule.span ℂ (Set.range T)

variable {G : Cpt} [IsLie G] (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G)
def HermitianGenerator (ρ : Rep G d) (X : CompactLieAlgebra G) : Mat d := -I • diff ((unitaryGroup (Fin d) ℂ).subtype.comp ρ.toMonoidHom) X
def Torus : Prop := Injective j ∧ ∀ W, (∀ Z, ⁅j Z, W⁆ = 0) ↔ W ∈ Set.range j
def Root (c : RealWeightSpace r) (X Y : CompactLieAlgebra G) : Prop := ∀ Z, ⁅j Z, X⁆ = c Z • Y ∧ ⁅j Z, Y⁆ = -c Z • X
def Roots : Set (RealWeightSpace r) := {c | c ≠ 0 ∧ ∃ X Y, X ≠ 0 ∧ Root j c X Y}
def Reg (H : RealCoordinateSpace₂ r) : Prop := Torus j ∧ ∀ c ∈ Roots j, c H ≠ 0
structure Pin (H : RealCoordinateSpace₂ r) where
  l : ℕ
  a : Fin l → RealWeightSpace r
  h : Fin l → RealCoordinateSpace₂ r
  X : Fin l → CompactLieAlgebra G
  Y : Fin l → CompactLieAlgebra G
  reg : Reg j H
  pos : ∀ i, 0 < a i H ∧ 0 < a i (h i)
  indep : LinearIndependent ℝ a
  root : ∀ i, Root j (a i) (X i) (Y i)
  cross : ∀ i k, ⁅X i, X k⁆ + ⁅Y i, Y k⁆ = 0 ∧ ⁅X i, Y k⁆ - ⁅Y i, X k⁆ = if i = k then j (h i) else 0
  line : ∀ i X' Y', Root j (a i) X' Y' → ∃ p q : ℝ, X' = p • X i + q • Y i ∧ Y' = p • Y i - q • X i
  mem : ∀ c ∈ Roots j, 0 < c H → c ∈ cone a
  span : LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) (Set.range j ∪ Set.range X ∪ Set.range Y) = ⊤
end
def Pin.e {d r : ℕ} {G : Cpt} [IsLie G] {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H} (P : Pin j H) (ρ : Rep G d) (i : Fin P.l) : Mat d := HermitianGenerator ρ (P.X i) - I • HermitianGenerator ρ (P.Y i)
def ForPin (Q : ∀ (G : Cpt) [IsLie G] (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (H : RealCoordinateSpace₂ r), Pin j H → Prop) : Prop := ∀ (G : Cpt) [IsLie G] r j H P, Q G r j H P

def St_wt : Prop := ∀ r : ℕ, LinearIndependent ℂ (fun (μ : RealWeightSpace r) (Z : RealCoordinateSpace₂ r) => exp (μ Z * I)) ∧ ∀ (d : ℕ) (T : RealCoordinateSpace₂ r → Mat d), Toral T →
  DirectSum.IsInternal (sp T) ∧ (∀ Z Z', (T Z * T Z').trace = ∑ᶠ μ : RealWeightSpace r, (finrank ℂ (sp T μ) * μ Z * μ Z' : ℂ)) ∧ ∀ M : Mat d, (∀ Z, Commute M (T Z)) → ∃ c : RealWeightSpace r →₀ ℂ,
    (∀ Z, (M * NormedSpace.exp (I • T Z)).trace = c.sum fun μ x => x * exp (μ Z * I)) ∧ ∀ μ (κ : ℂ), (∀ v ∈ sp T μ, M *ᵥ v = κ • v) → c μ = κ * finrank ℂ (sp T μ)
def St_simple : Prop := ∀ (d r : ℕ) (T : RealCoordinateSpace₂ r → Mat d) L H, Cartan T L H → ∃ (l : ℕ) (a : Fin l → RealWeightSpace r) (h : Fin l → RealCoordinateSpace₂ r) (e : Fin l → Mat d), Ladder T a h e ∧ Normed T a h ∧
  (∀ i, 0 < a i H) ∧ L = .lieSpan ℂ _ (Set.range T ∪ Set.range e ∪ Set.range fun i => (e i)ᴴ) ∧ ∀ c, ∀ x ∈ L, x ≠ 0 → HasWt T c x → 0 < c H → c ∈ cone a
def St_indep : Prop := (∀ (d r l : ℕ) (T : RealCoordinateSpace₂ r → Mat d) L H (a : Fin l → RealWeightSpace r) h e, Cartan T L H → Ladder T a h e → Normed T a h → (∀ i, e i ∈ L ∧ 0 < a i H) →
    LinearIndependent ℝ a ∧ ∀ i, 0 < a i (h i) ∧ ∀ x ∈ L, HasWt T (a i) x → x ∈ ℂ ∙ e i) ∧
  ∀ (r l l' : ℕ) (a : Fin l → RealWeightSpace r) (a' : Fin l' → RealWeightSpace r), LinearIndependent ℝ a → LinearIndependent ℝ a' → cone a = cone a' → ∃ σ : Fin l ≃ Fin l', a' ∘ σ = a
def St_words : Prop := ∀ (d r l : ℕ) (T : RealCoordinateSpace₂ r → Mat d) (a : Fin l → RealWeightSpace r) h e μ v, Ladder T a h e → High T e μ v → (∀ w, word e v w ∈ sp T (μ - (w.map a).sum)) ∧
  (∀ x ∈ gen e v, (∀ Z, T Z *ᵥ x ∈ gen e v) ∧ ∀ i, e i *ᵥ x ∈ gen e v ∧ (e i)ᴴ *ᵥ x ∈ gen e v) ∧ (∀ i, word e v [i] = 0 ↔ μ (h i) = 0) ∧
  ∀ (d' : ℕ) (T' : RealCoordinateSpace₂ r → Mat d') e' v', Ladder T' a h e' → High T' e' μ v' → gen e v = ⊤ → ∃ B : Matrix (Fin d') (Fin d) ℂ, Bᴴ * B = 1 ∧
    (∀ Z, B * T Z = T' Z * B) ∧ ∀ i, B * e i = e' i * B ∧ B * (e i)ᴴ = (e' i)ᴴ * B
def St_mono : Prop := ∀ (G : Cpt) [IsLie G] (A : Submodule ℝ (CompactLieAlgebra G)) (g : G), (∀ X ∈ A, Ad g X = X ∧ ∀ Y ∈ A, ⁅X, Y⁆ = 0) →
  ∃ X ∈ A, ∀ m : ℕ, 0 < m → ∀ Y ∈ A, Exp Y ∈ closure (Set.range fun n : ℕ => (g * Exp X) ^ (m * n))
def St_roots : Prop := ∀ (G : Cpt) [IsLie G], (∃ (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (H : RealCoordinateSpace₂ r), Reg j H) ∧
  (∀ (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G), Injective j → (∀ Z Z', ⁅j Z, j Z'⁆ = 0) → (∀ A : Submodule ℝ (CompactLieAlgebra G), (∀ X ∈ A, ∀ Y ∈ A, ⁅X, Y⁆ = 0) → finrank ℝ A ≤ r) → Torus j) ∧ ∀ (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G), Torus j → (Roots j).Finite ∧
  ∀ H, Reg j H ↔ ∀ W, ⁅j H, W⁆ = 0 → W ∈ Set.range j
def St_pin : Prop := ∀ (G : Cpt) [IsLie G] (r d : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) H (π : Rep G d), Injective π → Reg j H → ∃ P : Pin j H, Normed (HermitianGenerator π ∘ j) P.a P.h
def St_top : Prop := ForPin fun G _ _ j H P => ∀ (d : ℕ) (ρ : Rep G d), Ladder (HermitianGenerator ρ ∘ j) P.a P.h (P.e ρ) ∧ (0 < d → ∃ μ v, High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v) ∧
  ∀ μ v, High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v → (∀ g ∈ G0 G, ∀ x ∈ gen (P.e ρ) v, (ρ g).1 *ᵥ x ∈ gen (P.e ρ) v) ∧
    (IrrOn (G0 G) ρ → gen (P.e ρ) v = ⊤ ∧ Peak (HermitianGenerator ρ (j H)) (μ H) v ∧ ∀ ν, sp (HermitianGenerator ρ ∘ j) ν ≠ ⊥ → μ - ν ∈ cone P.a)
def St_ext : Prop := ∀ (G : Cpt) [IsLie G] (n : ℕ) (π : Rep G n) (X Y : CompactLieAlgebra G), ⁅X, Y⁆ = 0 → (HermitianGenerator π X * HermitianGenerator π Y).trace ≠ 0 →
  ∃ (d : ℕ) (ρ : Rep G d) (c : ℝ) (v : Fin d → ℂ), IrrOn Set.univ ρ ∧ Peak (HermitianGenerator ρ X) c v ∧ HermitianGenerator ρ Y *ᵥ v ≠ 0
def SatoTateAuxiliaryProperty : Prop := ForPin fun G _ r j H P => (∀ Z ≠ 0, ∃ (d : ℕ) (ρ : Rep G d) (μ : RealWeightSpace r) (v : Fin d → ℂ), High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v ∧ μ Z ≠ 0) ∧
  ∀ i, ∃ (d : ℕ) (ρ : Rep G d) (μ : RealWeightSpace r) (v : Fin d → ℂ), IrrOn Set.univ ρ ∧ High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v ∧ Peak (HermitianGenerator ρ (j H)) (μ H) v ∧ μ (P.h i) ≠ 0
def St_inner : Prop := (ForPin fun G _ _ j _ P => (∀ Z, (∀ i, exp (P.a i Z * I) = 1) → Ad (Exp (j Z)) = 1) ∧
    ∀ b : CompactLieAlgebra G →ₗ⁅ℝ⁆ CompactLieAlgebra G, (∀ Z, b (j Z) = j Z) → ∃ Z, ∀ W, b W = Ad (Exp (j Z)) W) ∧
  ∀ (G : Cpt) [IsLie G] [ConnectedSpace G] (b : G →ₜ* G), (∀ g, IsConj g (b g)) → ∃ y, ∀ g, b g = y * g * y⁻¹
def St_tori : Prop := ∀ (G G' : Cpt) [IsLie G] [IsLie G'] (R : G → G' → Prop), Match R →
  ∃ (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (j' : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G') (H : RealCoordinateSpace₂ r), Reg j H ∧ Reg j' H ∧ ∀ Z, R (Exp (j Z)) (Exp (j' Z))
def McMullenTheorem : Prop := ∀ (G G' : Cpt) [IsLie G] [IsLie G'] [ConnectedSpace G] [ConnectedSpace G'] (R : G → G' → Prop), Match R → ∃ φ : G ≃ₜ* G', ∀ g, R g (φ g)
def GantmacherDeSiebenthal : Prop := ∀ (G : Cpt) [IsLie G] (g₀ : G), ∃ (g : G) (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (H : RealCoordinateSpace₂ r), g₀⁻¹ * g ∈ G0 G ∧ Reg j H ∧ Ad g (j H) = j H
def St_act : Prop := ForPin fun G _ r j H P => ∀ g : G, Ad g (j H) = j H → (g ∈ G0 G → ∃ Z, Ad g = Ad (Exp (j Z))) ∧ ∃ (β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r) (σ : Equiv.Perm (Fin P.l)),
  (∀ Z, Ad g (j Z) = j (β Z)) ∧ (∀ i Z, P.a (σ i) (β Z) = P.a i Z) ∧ (∀ (d : ℕ) (ρ : Rep G d) i, ∃ c : ℂ, c ≠ 0 ∧ (ρ g).1 * P.e ρ i = c • (P.e ρ (σ i) * (ρ g).1)) ∧
  (∀ Z, ∃ Z₁ Z₂, β Z₂ = Z₂ ∧ Z = Z₂ + Z₁ - β.symm Z₁) ∧ ∀ θ : Fin P.l → ℝ, θ ∘ σ = θ → ∃ Z, β Z = Z ∧ ∀ i, P.a i Z = θ i
def St_cliff : Prop := ∀ (G : Cpt) (K : Subgroup G) [K.Normal] (d : ℕ) (ρ : Rep G d),
  (∀ g, K.FiniteIndex → Subgroup.zpowers g ⊔ K = ⊤ → IrrOn Set.univ ρ → tr ρ g ≠ 0 → IrrOn K ρ) ∧
  (IsClosed (K : Set G) → IrrOn K ρ → ∀ f, IsUnitaryRepCharacter f → (∀ x ∈ K, f x = tr ρ x) → ∃ s : G →ₜ* Circle, K ≤ componentMapKernel s ∧ ∀ g, f g = s g * tr ρ g)
def St_orbit : Prop := ForPin fun G _ _ j H P => ∀ (g : G) (k : ℕ) i W, Subgroup.zpowers g ⊔ G0 G = ⊤ → Ad g (j H) = j H → Ad g (j W) = j W →
  (∀ Z Z', Ad (g ^ k) (j Z) = j Z' → P.a i Z' = P.a i Z) →
  (∀ (d : ℕ) (ρ : Rep G d), IrrOn (G0 G) ρ → ∃ s : ℂ, ∀ Z, Ad g (j Z) = j Z → tr ρ (g ^ k * Exp (j (Z + W))) = s * tr ρ (g ^ k * Exp (j Z))) → exp (P.a i W * I) = 1
def St_twist : Prop := ForPin fun G _ _ j H _ => ∀ g g₁ : G, Subgroup.zpowers g ⊔ G0 G = ⊤ → g⁻¹ * g₁ ∈ G0 G → Ad g (j H) = j H → Ad g₁ (j H) = j H →
  (∀ (d k : ℕ) (ρ : Rep G d), IrrOn (G0 G) ρ → ∃ s : ℂ, ∀ Z, Ad g (j Z) = j Z → tr ρ (g₁ ^ k * Exp (j Z)) = s * tr ρ (g ^ k * Exp (j Z))) →
  ∃ Z, Ad (Exp (j Z) * g₁ * (Exp (j Z))⁻¹) = Ad g
def St_rig : Prop := ∀ (G : Cpt) [IsLie G] (g₀ : G) (m : ℕ), Subgroup.zpowers g₀ ⊔ G0 G = ⊤ → 0 < m → g₀ ^ m ∈ G0 G → ∃ (x : G) (t : G0 G), g₀⁻¹ * x ∈ G0 G ∧ x ^ m = t ∧ Sharp t ∧
  ∀ x₁, x⁻¹ * x₁ ∈ G0 G → Commute x₁ t.1 → (∀ (d k : ℕ) (ρ : Rep G d), IrrOn (G0 G) ρ → ∃ s : ℂ, ∀ n : ℕ, tr ρ (x₁ ^ k * t.1 ^ n) = s * tr ρ (x ^ k * t.1 ^ n)) →
    ∃ y ∈ G0 G, Commute y t.1 ∧ x⁻¹ * (y * x₁ * y⁻¹) ∈ Subgroup.centralizer (G0 G : Set G)

end GeneralLinearForms.Unique
