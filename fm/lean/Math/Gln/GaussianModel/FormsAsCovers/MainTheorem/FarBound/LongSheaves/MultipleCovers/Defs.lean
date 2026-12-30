import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit

noncomputable section

namespace FormsAsCovers.Summit.Far.Double

open Grand.Limit Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {h : (convex P).Convex} {A : Native X}

def equationDefect (Γ Z : Deg h → A.Sub) (G a : Deg h) : ℝ≥0∞ := 𝔤 (Γ (a + G)) (Γ a ⊔ Z (a + G)) + 𝔤 (Γ a ⊓ Z (a + G)) (Z a)

abbrev Lasts (Γ Z : Deg h → A.Sub) (G a : Deg h) (η : ℝ≥0) : Prop := equationDefect Γ Z G a ≤ η

variable (A ι) in
def each : Module.End A.R A.N →+* Module.End A.R (ι → A.N) := ⟨⟨⟨(·.compLeft ι), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

@[simp] theorem each_apply (f v i) : each ι A f v i = f (v i) := rfl

variable (A ι) in
abbrev power : Native X := ⟨A.R, ι → A.N, (each ι A).comp A.y⟩

instance (priority := low) powerModule : Module (power ι A).R A.N := A.module

variable [Fintype ι] [DecidableEq ι] {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

def along (J : Finset ι) (U : Submodule R V) : Submodule R (ι → V) := .pi .univ fun i => if i ∈ J then U else ⊥

def total (φ : ι → Module.End R V) : (ι → V) →ₗ[R] V := ∑ i, φ i ∘ₗ .proj i

def joint (J : Finset ι) (φ : ι → Module.End R V) (G : Deg h) (Γ Z : Deg h → Submodule R V) (a : Deg h) : Submodule R (ι → V) :=
  along J (Γ a) ⊓ (Z (a + G)).comap (total φ)

structure Repeats (J : Finset ι) (φ : ι → Module.End A.R A.N) (G : Deg h) (Γ : Deg h → A.Sub) : Prop where
  nonneg : 0 ≤ G.1
  one : ∃ o ∈ J, φ o = 1
  comm (i : ι) : Commutes (A.action h).hom (A.action h).hom (φ i)
  maps (i : ι) (a : Deg h) : Γ a ≤ (Γ (a + G)).comap (φ i)

end FormsAsCovers.Summit.Far.Double
