import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.WeightPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

def IsNarrowClassRepresentatives (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (𝒜 : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  (∀ 𝔱 ∈ 𝒜, 𝔱 ≠ ⊥) ∧ ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ → ∃ 𝔱 ∈ 𝒜, ∃ α β : 𝓞 (Fx W),
    HilbertQuasimodularForms.Pos α ∧ HilbertQuasimodularForms.Pos β ∧ Ideal.span {α} * 𝔞 = Ideal.span {β} * 𝔱

def HasModularSeriesAwayFromLevel (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W))))
    (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  ∃ y : Ideal (𝓞 (Fx W)) → Qb,
    (∀ 𝔫, IsCoprime 𝔫 (Ideal.span {(N : 𝓞 (Fx W))}) → y 𝔫 = x 𝔫) ∧
    (∀ 𝔫 : Ideal (𝓞 (Fx W)), 𝔫 ≠ ⊥ → ‖((y 𝔫 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ 2) ∧
    ∀ 𝔱 ∈ 𝒜, HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M) (fun τ => 2 + 2 * (k τ : ℤ)) (HilbertQuasimodularForms.ev (sr W y k 𝔱 1))

def N1c : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl 2)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  ∃ (h C : ℕ) (σ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → Fin h)
    (κ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → HilbertQuasimodularForms.T (Fx W) →
      Matrix (Fin 2) (Fin 2) (PadicAlgCl 2))
    (M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W)))) (𝒴 : Set (Ideal (𝓞 (Fx W)) → Qb))
    (wt : (Ideal (𝓞 (Fx W)) → Qb) → HilbertQuasimodularForms.T (Fx W) → ℕ),
    h ≠ 0 ∧ M ≠ 0 ∧ IsNarrowClassRepresentatives W 𝒜 ∧
    (∀ 𝔭 i j τ a b, ‖(κ 𝔭 i j τ - 1) a b‖ ≤ ‖(2 : PadicAlgCl 2)‖) ∧
    (∀ k, k ≠ 0 → Submodule.pi Set.univ (fun _ : Fin h => EvenMultidegreePolynomials W k) =
      ⨆ x ∈ {x ∈ 𝒴 | wt x = k}, HeckeJointEigenspace W N σ κ j2 k x) ∧
    ∀ x ∈ 𝒴, wt x ≠ 0 ∧ HeckeJointEigenspace W N σ κ j2 (wt x) x ≠ ⊥ ∧
      Module.finrank (PadicAlgCl 2) (HeckeJointEigenspace W N σ κ j2 (wt x) x) ≤ C ∧ IsMultiplicativeSystem W N x ∧
      (∀ d : ℕ, (∀ τ, wt x τ ≤ d) → (∀ s : Qb ≃+* Qb, ⇑s ∘ x ∈ 𝒴 ∧ ∀ τ, wt (⇑s ∘ x) τ ≤ d) ∧
        ∀ 𝔫, IsIntegral ℤ ((Ideal.absNorm 𝔫 : Qb) ^ d * x 𝔫)) ∧
      HasModularSeriesAwayFromLevel W N M 𝒜 (wt x) x ∧
      ∃ (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] E)
        (r : W →* GL (Fin 2) E), Continuous r ∧
        Lc W ((algebraMap ℚ_[2] E).comp PadicInt.Coe.ringHom) St r ∧
        (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
        ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
          (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl 2) = j2 (x (pu W u))

end RealQuadraticModularity
end G
end PadicSections
