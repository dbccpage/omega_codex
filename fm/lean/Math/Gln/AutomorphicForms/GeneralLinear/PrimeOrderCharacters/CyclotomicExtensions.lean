import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.PrimeOrderCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def St_cheb : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L], (∀ᶠ W : Pl L in cofinite, W.asIdeal.inertiaDeg (𝓞 k) = 1) → Module.finrank k L = 1
def St_dirCyc : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) [NeZero m], ∃ (L : Type) (_ : Field L) (_ : NumberField L)
  (_ : Algebra k L) (_ : IsGalois k L) (t : Gal(L/k) →* (ZMod m)ˣ), Function.Injective t ∧ t.range.index ≤ Module.finrank ℚ k ∧
  ∀ W : Pl L, (m : 𝓞 k) ∉ (W.under (𝓞 k)).asIdeal → (∀ s ∈ W.asIdeal.inertia Gal(L/k), t s = 1) ∧
    ∀ σ : Gal(L/k), IsArithFrobAt (𝓞 k) σ W.asIdeal →
      ((t σ : (ZMod m)ˣ) : ZMod m) = (Ideal.absNorm (W.under (𝓞 k)).asIdeal : ZMod m)
def CharactersAreCyclotomic (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] : Prop :=
  (HasUniformConjugation F → HasUniformConjugation K) ∧
  ∃ m : ℕ, m ≠ 0 ∧ ∀ ψ : Gal(K/F) →* ℂˣ, ∃ χ : DirichletCharacter ℂ m, ∀ v : Pl F, (m : 𝓞 F) ∉ v.asIdeal →
    ∃ (W : Pl K) (σ : Gal(K/F)), W.under (𝓞 F) = v ∧ IsArithFrobAt (𝓞 F) σ W.asIdeal ∧ (ψ σ : ℂ) = χ (Ideal.absNorm v.asIdeal)
def St_dirKer : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] (ψ : Gal(L/k) →* ℂˣ), (∀ᶠ v : Pl k in cofinite, ∀ (W : Pl L) (σ : Gal(L/k)), W.under (𝓞 k) = v →
    IsArithFrobAt (𝓞 k) σ W.asIdeal → ψ σ = 1) → ψ = 1
def St_dir : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k], Θ.Chr k → ∀ (m : ℕ) [NeZero m] (T : Finset (Pl k)),
  (∀ v, (m : 𝓞 k) ∈ v.asIdeal → v ∈ T) → ∃ U : Subgroup (ZMod m)ˣ, U.index ≤ Module.finrank ℚ k ∧
    ∀ χ : DirichletCharacter ℂ m, Θ.Cusp T (ch fun v => χ (Ideal.absNorm v.asIdeal)) ∧
      ((∀ᶠ v : Pl k in cofinite, χ (Ideal.absNorm v.asIdeal) = 1) → ∀ x ∈ U, χ x = 1)

end GeneralLinearForms.PrimeOrderCharacters
