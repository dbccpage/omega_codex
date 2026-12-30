import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section
namespace FormsAsCovers.Bound.Flat
open RamanujanBound

structure Values : Type 1 where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]

attribute [instance] Values.ring Values.algebra Values.big

structure Mod (Λ : Type) [Ring Λ] (V : Values) : Type 1 where
  M : Type
  [group : AddCommGroup M]
  [module : Module V.R M]
  finite : moduleLength V.R M ≠ ⊤
  act : Λ →+* Module.End V.R M

attribute [instance] Mod.group Mod.module

variable {Λ : Type} [Ring Λ] {V V' : Values}

namespace Mod
variable (W : Mod Λ V)

def len : ℝ := (moduleLength V.R W.M).toReal

def dim (K : Submodule V.R W.M) : ℝ := (moduleLength V.R K).toReal

def corank (a : Λ) : ℝ := W.len - W.dim (LinearMap.range (W.act a))

def top (t g : Λ) : ℝ := W.len - W.dim (LinearMap.range (W.act t) ⊔ LinearMap.range (W.act g))

def Lies (Z : Set Λ) : Prop := ∀ z ∈ Z, IsNilpotent (W.act z)

def Short (A B C : Mod Λ V) : Prop := ∃ (f : A.M →ₗ[V.R] B.M) (g : B.M →ₗ[V.R] C.M), Function.Injective f ∧ Function.Exact f g ∧
  Function.Surjective g ∧ (∀ a x, f (A.act a x) = B.act a (f x)) ∧ ∀ a x, g (B.act a x) = C.act a (g x)

def Subquotient (B : Mod Λ V) : Prop := ∃ K K' Q, Short K' B Q ∧ Short K K' W

inductive Tiles (B : Mod Λ V) : ℕ → Mod Λ V' → Prop
  | one {W : Mod Λ V'} : W.top = B.top → Tiles B 1 W
  | ext {i j} {A W C : Mod Λ V'} : Short A W C → Tiles B i A → Tiles B j C → Tiles B (i + j) W

end Mod

structure IsGauge (Z : Set Λ) (C : ℝ) (μ : ∀ ⦃V⦄, Mod Λ V → ℝ) : Prop where
  nonneg {V : Values} {W : Mod Λ V} : W.Lies Z → 0 ≤ μ W
  le {V : Values} {W : Mod Λ V} : W.Lies Z → μ W ≤ C * W.len
  subadditive {V : Values} {A B Q : Mod Λ V} : B.Lies Z → A.Short B Q → μ B ≤ μ A + μ Q
  linear {V V₁ V₂ : Values} {W : Mod Λ V} {W₁ : Mod Λ V₁} {W₂ : Mod Λ V₂} {s t : ℝ} : W.Lies Z → W₁.Lies Z → W₂.Lies Z → 0 < s → 0 < t →
    (∀ a, W.corank a = s * W₁.corank a + t * W₂.corank a) → μ W = s * μ W₁ + t * μ W₂

structure Band (Λ : Type) [Ring Λ] where
  y : Λ
  central (a : Λ) : Commute y a
  G : Submonoid Λ
  Z : Set Λ

namespace Band
variable (𝔹 : Band Λ)

structure Depth (b : ℕ) (W : Mod Λ V) : Prop where
  lies : W.Lies 𝔹.Z
  zero : W.act (𝔹.y ^ b) = 0

def defect (b : ℕ) (W : Mod Λ V) : ℝ := b * W.corank 𝔹.y - W.len

def weight (W : Mod Λ V) (c : ℕ) : Λ → ℝ := W.top (𝔹.y ^ c)

structure IsGeneric (b : ℕ) (v : ℕ → Λ → ℝ) : Prop where
  mem : v ∈ closure {v | ∃ (V : Values) (W : Mod Λ V), 𝔹.Depth b W ∧ 𝔹.weight W = v}
  generic : ∀ g ∈ 𝔹.G, v b g = 0
  flat : v b 0 = b * v 1 0

def HasSubbands : Prop := ∀ b ≥ 2, ∀ f : (ℕ → Λ → ℝ) →L[ℝ] ℝ, (∀ v, 𝔹.IsGeneric b v → f v ∈ Set.Icc 0 (v 1 0)) →
  ∀ ε > 0, ∃ e : Λ, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ v, 𝔹.IsGeneric b v → ∀ c ≥ 1, |f v - s * v c e| ≤ ε * v 1 0

def Steady (η : ℝ) (μ : ∀ ⦃V⦄, Mod Λ V → ℝ) : Prop := ∀ c, ∃ s : Finset Λ, ∃ g ∈ 𝔹.G, ∃ δ > 0, ∀ ⦃V V'⦄ (W : Mod Λ V) (W' : Mod Λ V'),
  𝔹.Depth c W → 𝔹.Depth c W' → W.len = 1 → W'.len = 1 → W.corank g ≤ δ → W'.corank g ≤ δ →
    (∀ a ∈ s, |W.corank a - W'.corank a| ≤ δ) → |μ W - μ W'| ≤ η

structure IsBox (b : ℕ) (B : Mod Λ V) (w : ℕ → Λ → ℝ) : Prop where
  depth : 𝔹.Depth b B
  flat : 𝔹.defect b B = 0
  tiles : w ∈ closure {v | ∃ (V' : Values) (W : Mod Λ V') (j : ℕ), 𝔹.Depth b W ∧ B.Tiles j W ∧ 𝔹.weight W = (j : ℝ) • v}
  generic : ∀ g ∈ 𝔹.G, w b g = 0

end Band
end FormsAsCovers.Bound.Flat
