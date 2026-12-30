import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

def EvenMultidegreePolynomials (W : Subgroup (HE.GK ℚ)) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) :
    Submodule (PadicAlgCl 2) (MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2)) :=
  MvPolynomial.weightedHomogeneousSubmodule (PadicAlgCl 2)
    (fun v : HilbertQuasimodularForms.T (Fx W) × Fin 2 => (Pi.single v.1 1 : HilbertQuasimodularForms.T (Fx W) → ℕ)) (fun τ => 2 * k τ)

def ac (W : Subgroup (HE.GK ℚ)) (κ : HilbertQuasimodularForms.T (Fx W) → Matrix (Fin 2) (Fin 2) (PadicAlgCl 2)) :
    MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2) →ₐ[PadicAlgCl 2]
      MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2) :=
  MvPolynomial.aeval fun v => ∑ j, κ v.1 v.2 j • MvPolynomial.X (v.1, j)

def HeckeJointEigenspace (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) {h : ℕ}
    (σ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → Fin h)
    (κ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → HilbertQuasimodularForms.T (Fx W) →
      Matrix (Fin 2) (Fin 2) (PadicAlgCl 2))
    (j2 : Qb →+* PadicAlgCl 2) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) :
    Submodule (PadicAlgCl 2) (Fin h → MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl 2)) :=
  Submodule.pi Set.univ (fun _ => EvenMultidegreePolynomials W k) ⊓
    ⨅ (𝔭 : Ideal (𝓞 (Fx W))) (_ : 𝔭.IsMaximal ∧ (N : 𝓞 (Fx W)) ∉ 𝔭) (i : Fin h),
      LinearMap.ker ((∑ j, (ac W (κ 𝔭 i j)).toLinearMap ∘ₗ LinearMap.proj (σ 𝔭 i j)) -
        j2 (x 𝔭) • LinearMap.proj i)

def N1b : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl 2)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  ∃ (h C : ℕ) (σ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → Fin h)
    (κ : (𝔭 : Ideal (𝓞 (Fx W))) → Fin h → Fin (Ideal.absNorm 𝔭 + 1) → HilbertQuasimodularForms.T (Fx W) →
      Matrix (Fin 2) (Fin 2) (PadicAlgCl 2))
    (M : Ideal (𝓞 (Fx W)) → ℕ) (𝒴 : Set (Ideal (𝓞 (Fx W)) → Qb))
    (wt : (Ideal (𝓞 (Fx W)) → Qb) → HilbertQuasimodularForms.T (Fx W) → ℕ),
    h ≠ 0 ∧ (∀ 𝔞, M 𝔞 ≠ 0) ∧
    (∀ 𝔭 i j τ a b, ‖(κ 𝔭 i j τ - 1) a b‖ ≤ ‖(2 : PadicAlgCl 2)‖) ∧
    (∀ k, Submodule.pi Set.univ (fun _ : Fin h => EvenMultidegreePolynomials W k) =
      ⨆ x ∈ {x ∈ 𝒴 | wt x = k}, HeckeJointEigenspace W N σ κ j2 k x) ∧
    ∀ x ∈ 𝒴, HeckeJointEigenspace W N σ κ j2 (wt x) x ≠ ⊥ ∧
      Module.finrank (PadicAlgCl 2) (HeckeJointEigenspace W N σ κ j2 (wt x) x) ≤ C ∧ IsMultiplicativeSystem W N x ∧
      (∀ d : ℕ, (∀ τ, wt x τ ≤ d) → (∀ s : Qb ≃+* Qb, ⇑s ∘ x ∈ 𝒴 ∧ ∀ τ, wt (⇑s ∘ x) τ ≤ d) ∧
        ∀ 𝔫, IsIntegral ℤ ((Ideal.absNorm 𝔫 : Qb) ^ d * x 𝔫)) ∧
      (∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ → ∀ n ∈ ({1, N} : Finset ℕ),
        HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) (M 𝔞)) (fun τ => 2 + 2 * (wt x τ : ℤ)) (HilbertQuasimodularForms.ev (sr W x (wt x) 𝔞 n))) ∧
      (wt x ≠ 0 → ∃ (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] E)
        (r : W →* GL (Fin 2) E), Continuous r ∧
        Lc W ((algebraMap ℚ_[2] E).comp PadicInt.Coe.ringHom) St r ∧
        (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
        ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
          (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl 2) = j2 (x (pu W u)))

end RealQuadraticModularity
end G
end PadicSections
