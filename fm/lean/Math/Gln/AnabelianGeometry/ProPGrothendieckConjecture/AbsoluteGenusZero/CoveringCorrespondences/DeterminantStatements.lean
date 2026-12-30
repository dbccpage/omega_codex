import Mathlib

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial
section
variable (p : ℕ) [Fact p.Prime]
abbrev RationalSubfieldOfPadics : Subfield ℚ_[p] := ⊥
variable (G E : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E]
structure Cy where
  (H I : Subgroup G)
  t : G → End ℚ_[p] E
  q : Fin 2 → End ℚ_[p] E
  anticommutingUnits : (∀ i, IsUnit (q i) ∧ ∀ σ ∈ I, Commute (t σ) (q i)) ∧ q 0 * q 1 = -(q 1 * q 0)
  mul : t 1 = 1 ∧ ∀ σ ∈ I, ∀ σ' ∈ I, t (σ * σ') = t σ * t σ'
  rb : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (g : G → End ℚ_[p] M) (n : ℕ) (j : Fin n → M →ₗ[ℚ_[p]] E), (∀ σ ∈ H, Bijective (g σ) ∧ ∀ i, j i ∘ₗ g σ = t σ ∘ₗ j i) →
    LinearIndependent ℚ_[p] j → n ≤ 2 * finrank ℚ_[p] M
variable {p G E} (C : Cy p G E) {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (g : G → End ℚ_[p] M) (L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E))
def IndependenceExtendsToPadics : Prop := ∀ (n : ℕ) (x : Fin n → M →ₗ[ℚ_[p]] E), (∀ i, x i ∈ L) → LinearIndependent (RationalSubfieldOfPadics p) x → LinearIndependent ℚ_[p] x
def Cy.EquivariantMaps₂ : Set (M →ₗ[ℚ_[p]] E) := {j | ∀ σ ∈ C.H, j ∘ₗ g σ = C.t σ ∘ₗ j}
def Cy.AttainsHomBound : Prop := (∀ σ ∈ C.H, Bijective (g σ)) ∧ ∃ j : Fin (2 * finrank ℚ_[p] M) → M →ₗ[ℚ_[p]] E, (∀ i, j i ∈ C.EquivariantMaps₂ g) ∧ LinearIndependent ℚ_[p] j
def Cy.IsStableMapSet (S : Set G) (N : Set (M →ₗ[ℚ_[p]] E)) : Prop := ∀ j ∈ N, (∀ i, C.q i ∘ₗ j ∈ N) ∧ ∀ σ ∈ S, C.t σ⁻¹ ∘ₗ j ∘ₗ g σ ∈ N
structure Cy.DeterminantHypotheses (S : Set G) (d : G) (m N : ℕ) : Prop where
  odd : p ≠ 2
  ac : FiniteDimensional ℚ_[p] M ∧ (∀ σ ∈ C.H, Bijective (g σ)) ∧ g 1 = 1 ∧ ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ'
  dk : S ⊆ C.I ∧ d ∈ S ∧ C.t d = 1 ∧ aeval (g d) (cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ ∀ σ ∈ C.I, Commute (g σ) (g d)
  rk : finrank ℚ_[p] M ≤ N * (p ^ m * (p - 1))
  la : IndependenceExtendsToPadics L ∧ ↑L ⊆ C.EquivariantMaps₂ g ∧ C.IsStableMapSet g C.I L
  tl : ∃ j ∈ L, j ≠ 0 ∧ ∃ γ : Fin N → S, ∀ i i', i ≠ i' → ∃ σ ∈ C.I, σ ^ N ∈ S ∧ ∃ a : Fin N → ℕ, ¬ a i ≡ a i' [MOD p ^ (m + 1)] ∧
    ∀ s δ, δ = d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹) → j ∘ₗ g δ = C.t δ ∘ₗ j
end
def ForAllStableMapModules (T : ∀ (p : ℕ) [Fact p.Prime] (G E M : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M], Cy p G E → (G → End ℚ_[p] M) →
    Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E) → Set G → G → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G E M : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] (C : Cy p G E) g L S d m N, C.DeterminantHypotheses g L S d m N → T p G E M C g L S d (N * (p ^ m * (p - 1)))
def S1 : Prop := ForAllStableMapModules fun p _ _ E M _ _ _ _ _ C g L S d r => ∀ D, D = Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) → finrank ℚ_[p] M = r ∧ finrank ℚ_[p] D = 2 * r ∧ ↑D = C.EquivariantMaps₂ g ∧ C.AttainsHomBound g ∧
  (∀ x, (∀ j ∈ L, j x = 0) → x = 0) ∧ (∀ N ≤ D, C.IsStableMapSet g S N → N = ⊥ ∨ N = D) ∧ ∀ h : End ℚ_[p] (M →ₗ[ℚ_[p]] E), (∀ j ∈ D, h j ∈ D ∧ (∀ i, h (C.q i ∘ₗ j) = C.q i ∘ₗ h j) ∧
    ∀ σ ∈ S, h (C.t σ⁻¹ ∘ₗ j ∘ₗ g σ) = C.t σ⁻¹ ∘ₗ h j ∘ₗ g σ) → ∃ c : ℚ_[p][X], ∀ j ∈ D, h j = j ∘ₗ aeval (g d) c
def S2 : Prop := ForAllStableMapModules fun p _ _ _ M _ _ _ _ _ C g _ _ _ _ => ∀ W : Submodule ℚ_[p] M, (∀ σ ∈ (C.H : Set _) ∪ C.I, ∀ x ∈ W, g σ x ∈ W) → W = ⊥ ∨ W = ⊤
def S3 : Prop := ForAllStableMapModules fun p _ _ _ M _ _ _ _ _ C g _ _ d _ => ∀ F : Subalgebra ℚ_[p] (End ℚ_[p] M), IsField F → g d ∈ F → (∀ f ∈ F, (∀ σ ∈ C.H, Commute f (g σ)) ∧ ∀ σ ∈ C.I, g σ * f * g σ⁻¹ ∈ F) →
  F ≤ Algebra.adjoin ℚ_[p] {g d}
def S4 : Prop := ForAllStableMapModules fun p _ G E M _ _ _ _ _ C g L S d _ => ∀ (W : Type) [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W] (g' : G → End ℚ_[p] W) (L' : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E))
  (Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] W)), IndependenceExtendsToPadics L' → L' ≠ ⊥ → C.IsStableMapSet g' S L' → ⨆ ψ ∈ Ψ, ψ.range = ⊤ → (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ (∀ σ ∈ S, ψ ∘ₗ g σ = g' σ ∘ₗ ψ) ∧ ∀ j ∈ L', j ∘ₗ ψ ∈ C.EquivariantMaps₂ g) →
  ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', j ∘ₗ ψ ∈ L
def S5 : Prop := ∀ (p r : ℕ) [Fact p.Prime] (E M W : Type) [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup W] [Module ℚ_[p] W] (L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E))
  (ι : Fin r → W →ₗ[ℚ_[p]] M) (e : Fin r → M →ₗ[ℚ_[p]] W), IndependenceExtendsToPadics L → ⨆ i, (e i).range = ⊤ → (∀ j ∈ L, ∀ i k, j ∘ₗ ι i ∘ₗ e k ∈ L) → IndependenceExtendsToPadics (Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ i, x = j ∘ₗ ι i})
def S6 : Prop := ∀ (p w : ℕ) [Fact p.Prime] (J : Matrix (Fin w) (Fin w) ℂ_[p]) (z s : Matrix (Fin w) (Fin w) ℚ_[p]) (c : ℂ_[p]) (g : End ℚ_[p] (z - 1).toLin'.range) (n : ℕ), p ≠ 2 → J.det ≠ 0 → z ^ p = 1 →
  (z.map (algebraMap _ _)).transpose * J * z.map (algebraMap _ _) = J → (s.map (algebraMap _ _)).transpose * J * s.map (algebraMap _ _) = c • J → Commute s z → (∀ v, (g v).1 = s.mulVec v) →
  finrank ℚ_[p] (z - 1).toLin'.range = 2 * n → algebraMap _ ℂ_[p] g.det = c ^ n
def OfL : Prop := (S1 → S2) ∧ (S1 → S3) ∧ (S1 → S4)
end ProPGrothendieck.AbsoluteGenusZero.N
