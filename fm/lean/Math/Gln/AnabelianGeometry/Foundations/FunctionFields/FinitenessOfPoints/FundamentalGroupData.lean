import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.GeneralPrime

noncomputable section

open Filter Topology Matrix

namespace PadicSections
namespace H

variable {A : Type} [AddCommGroup A]

def AbelianizationCocycleData (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F]
    (x : Fin 3 × Bool → F) (Γ : Type) [Group Γ] (α' : Γ →* MulAut F)
    (ab : F → (Fin 3 × Bool → ℤ_[p])) (ρ : Γ →* Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p])
    (ka : Γ → (Fin 3 × Bool → ℤ_[p])) : Prop :=
  Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
  (∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f) ∧ (∀ g h, ka (g * h) = ka g + ρ g *ᵥ ka h) ∧
  (∀ γ, ρ γ = 1 → ∃ t : F, ab t = ka γ ∧
    ∀ f, (t * f * t⁻¹)⁻¹ * α' γ f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)) ∧
  ∃ (K : Submodule ℤ_[p] (Fin 3 × Bool → ℤ_[p])) (h : Fin 2 → Γ)
    (I : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p]) (d : ℤ) (N : ℕ),
    (∀ k ∈ K, ∃ γ, ρ γ = 1 ∧ ka γ = k) ∧ (∀ γ, ρ γ = 1 → ka γ ∈ K) ∧
    I * I = -1 ∧ 1 ≤ N ∧ ρ (h 1) = (-1 + 2 • I) ^ N ∧ ρ (h 0) = (d : ℤ_[p]) • 1 ∧ d ≠ 1 ∧
    (∀ k, ∃ M, ρ (h k) = 1 + (p : ℤ_[p]) • M)

def CocycleCoboundaryDichotomy (p : ℕ) [Fact p.Prime] : Prop := 5 ≤ p → (∀ t : ZMod p, t ^ 2 ≠ -1) →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin 3 × Bool → F) (Γ : Type) [Group Γ]
    (α' : Γ →* MulAut F) (ab : F → (Fin 3 × Bool → ℤ_[p]))
    (ρ : Γ →* Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p]) (ka : Γ → (Fin 3 × Bool → ℤ_[p])),
    AbelianizationCocycleData p F x Γ α' ab ρ ka →
    RankTwoGroupHypotheses p 3 F x Γ α' ∨ ∃ (e : ℕ) (t : Fin 3 × Bool → ℤ_[p]),
      ∀ g, (p : ℤ_[p]) ^ e • ka g = (ρ g - 1) *ᵥ t

def TPiGeo (p : ℕ) [Fact p.Prime] (D : JacobianGaloisData A) : Prop :=
  ∀ (j : TOm →+* PadicAlgCl p) (L : IntermediateField ℚ TOm),
  FiniteDimensional ℚ L → ∀ (c : ℕ → TOm × TOm), Function.Injective c →
  (∀ i, c i ∈ testPtsIn L) → ∀ X : PadicAlgCl p × PadicAlgCl p,
  Tendsto (fun i => (j (c i).1, j (c i).2)) atTop (𝓝 X) →
  ∃ (S : Finset ℕ) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (x : Fin 3 × Bool → F) (α : B.AbsGaloisGroup L →* MulAut F) (cc : ℕ → B.AbsGaloisGroup L → F),
    p ∈ S ∧ IsPresented p F x {surfaceWord 3} ∧ (∀ γ, Continuous (α γ)) ∧
    (∀ i, IsCocycle α (cc i)) ∧ B.UnrStage L S F α cc ∧ B.ContStage L F α cc ∧
    B.SpecStage L S F α cc (TOm × TOm) c ∧ B.KummerTwistedSectionsFinitelyManyPoints L F α cc ∧
    ∀ (c₀ : B.AbsGaloisGroup L → F) (α' : B.AbsGaloisGroup L →* MulAut F) (φ : ℕ → ℕ),
      IsCocycle α c₀ → B.IsConjugatedByCocycle α α' c₀ → StrictMono φ →
      (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
        ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, B.rel (cc (φ i)) c₀ γ ∈ U) →
      (∀ σ ∈ B.InertiaElementsOver₂ L {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) →
      ∃ (ab : F → (Fin 3 × Bool → ℤ_[p]))
        (ρ : B.AbsGaloisGroup L →* Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p])
        (ka : B.AbsGaloisGroup L → (Fin 3 × Bool → ℤ_[p])),
        AbelianizationCocycleData p F x (B.AbsGaloisGroup L) α' ab ρ ka ∧
        ((∃ (e : ℕ) (t : Fin 3 × Bool → ℤ_[p]), ∀ g, (p : ℤ_[p]) ^ e • ka g = (ρ g - 1) *ᵥ t) →
          ∃ c' ∈ testPts TOm, (j c'.1, j c'.2) = X ∧ ∃ n : ℕ, 1 ≤ n ∧ n • D.κ c' = 0)

theorem fundamentalGroupAtPrime_of_geometric (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hsq : ∀ t : ZMod p, t ^ 2 ≠ -1)
    (D : JacobianGaloisData A) (h3 : CocycleCoboundaryDichotomy p) (hg : TPiGeo p D) : TestCurveFundamentalGroupAtPrime p D := by
  intro j L hL c hc hcL X hT
  obtain ⟨S, F, i1, i2, i3, x, α, cc, hS, hx, hα, hcc, hU, hCo, hSp, hK, hrest⟩ :=
    hg j L hL c hc hcL X hT
  refine ⟨S, F, i1, i2, i3, x, α, cc, hS, hx, hα, hcc, hU, hCo, hSp, hK, ?_⟩
  intro c₀ α' φ h₀ hR hφ hconv hun
  obtain ⟨ab, ρ, ka, hD, apply_eq_root_pow_mul⟩ := hrest c₀ α' φ h₀ hR hφ hconv hun
  rcases h3 hp hsq F x _ α' ab ρ ka hD with h | h
  · exact Or.inl h
  · exact Or.inr (apply_eq_root_pow_mul h)

end H
end PadicSections

end
