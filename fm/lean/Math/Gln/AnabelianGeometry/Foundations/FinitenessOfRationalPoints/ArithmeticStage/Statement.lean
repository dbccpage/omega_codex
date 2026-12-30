import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RigidFormStatement


namespace PadicSections
namespace B

def ArithStage : Prop :=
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
      PureGroupHypothesis p g Fg x (AbsGaloisGroup k) α'

theorem rationalPointsFinite_of_rigidLimit_of_pureGroupTheorem (hA : ArithStage) (hG : SectionsUnramifiedLimitRigid) (hT : ThmCPure) :
    FunctionFieldFinitelyManyPoints.{0} := by
  intro K F _ _ _ _ hF hg
  by_contra hfin
  obtain ⟨p, _, hp, g, hg4, k, _, _, S, hS, Fg, _, _, _, x, hx, α, hα, Y, pt, hpt, c, hc, hU,
    hC, hSp, hK, hL⟩ := hA K F hF hg hfin
  obtain ⟨c₀, α', φ, h1, h2, h3, h4, h5, h6⟩ :=
    hG p hp g (by omega) k S hS Fg x hx α hα Y pt hpt c hc hU hC hSp hK
  have hα' : ∀ γ, Continuous (α' γ) := fun γ => by
    have e : (α' γ : Fg → Fg) = fun f => c₀ γ * α γ f * (c₀ γ)⁻¹ := funext (h2 γ)
    rw [e]
    exact (continuous_const.mul (hα γ)).mul continuous_const
  exact h6 (pureGroupConclusion_of_pureGroupHypothesis hT p hp g hg4 Fg x hx _ α' hα' (hL c₀ α' φ h1 h2 h3 h4 h5))

end B
end PadicSections
