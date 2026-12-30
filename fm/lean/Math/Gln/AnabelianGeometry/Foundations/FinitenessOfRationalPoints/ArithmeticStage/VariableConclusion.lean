import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.Statement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.StrassmannWronskianStatements


open Matrix

namespace PadicSections
namespace B

def ArithShape (Kc : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg],
    (Fin g × Bool → Fg) → ∀ (k : Type) [Field k], (AbsGaloisGroup k →* MulAut Fg) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧ ∃ g : ℕ, 4 ≤ g ∧
  ∃ (k : Type) (_ : Field k) (_ : NumberField k) (S : Finset ℕ), p ∈ S ∧
  ∃ (Fg : Type) (_ : Group Fg) (_ : TopologicalSpace Fg) (_ : IsTopologicalGroup Fg)
    (x : Fin g × Bool → Fg), IsPresented p Fg x {surfaceWord g} ∧
  ∃ α : AbsGaloisGroup k →* MulAut Fg, (∀ γ, Continuous (α γ)) ∧
  ∃ (Y : Type) (pt : ℕ → Y), Function.Injective pt ∧
  ∃ c : ℕ → AbsGaloisGroup k → Fg, (∀ i, IsCocycle α (c i)) ∧
    UnrStage k S Fg α c ∧ ContStage k Fg α c ∧ SpecStage k S Fg α c Y pt ∧ KummerTwistedSectionsFinitelyManyPoints k Fg α c ∧
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ),
      IsCocycle α c₀ → IsConjugatedByCocycle α α' c₀ → StrictMono φ →
      (∀ U : Subgroup Fg, U.Normal → IsOpen (U : Set Fg) →
        ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) →
      (∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) →
      Kc p g Fg x k α'

theorem arithStage_of_shape
    (h : ArithShape fun p _ g Fg _ _ x k _ α' => PureGroupHypothesis p g Fg x (AbsGaloisGroup k) α') : ArithStage :=
  h

theorem ArithShape.mono
    {Kc₁ Kc₂ : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg],
      (Fin g × Bool → Fg) → ∀ (k : Type) [Field k], (AbsGaloisGroup k →* MulAut Fg) → Prop}
    (hm : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
      (x : Fin g × Bool → Fg) (k : Type) [Field k] (α' : AbsGaloisGroup k →* MulAut Fg),
      Kc₁ p g Fg x k α' → Kc₂ p g Fg x k α') (h : ArithShape Kc₁) : ArithShape Kc₂ := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, _, hp, g, hg4, k, _, _, S, hS, Fg, _, _, _, x, hx, α, hα, Y, pt, hpt, c, hc, hU,
    hC, hSp, hK, hL⟩ := h K F hF hg hinf
  exact ⟨p, inferInstance, hp, g, hg4, k, inferInstance, inferInstance, S, hS, Fg, inferInstance,
    inferInstance, inferInstance, x, hx, α, hα, Y, pt, hpt, c, hc, hU, hC, hSp, hK,
    fun c₀ α' φ h1 h2 h3 h4 h5 => hm p g Fg x k α' (hL c₀ α' φ h1 h2 h3 h4 h5)⟩

def LimitActionModuleData (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (x : Fin g × Bool → Fg) (k : Type) [Field k] (α' : AbsGaloisGroup k →* MulAut Fg) : Prop :=
  ∃ (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f) ∧
  ∃ Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
    (∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u) ∧
  ∃ (h : Fin 2 → AbsGaloisGroup k) (A : Fin 2 → Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ k, IsFirstOrderLogarithm ρ (h k) (A k)) ∧
    (∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u ∈ Wl, A 0 *ᵥ u = c • u) ∧
    (∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u])

theorem arithStage_of_limitActionModuleData (h84 : InnerModuleRankThreePencil) (h : ArithShape LimitActionModuleData) : ArithStage := by
  apply arithStage_of_shape
  refine ArithShape.mono (fun p _ g Fg _ _ x k _ α' hK => ?_) h
  obtain ⟨ab, ρ, h1, h2, h3, h4, Wl, h5, h6, hh, A, h7, h8, h9⟩ := hK
  exact h84 p g Fg x (AbsGaloisGroup k) α' ab ρ h1 h2 h3 h4 Wl h5 h6 hh A h7 h8 h9

end B
end PadicSections
