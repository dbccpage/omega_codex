import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.ConjugateSymmetry
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open ArtinGalois.AW ArtinGalois.AW.Places

theorem isEntireRankinSelbergExtension_conj {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (g₁ g₂ : ℂ → ℂ)
    (h₁ : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g₁) (h₂ : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π' π g₂) (z : ℂ) : g₂ (conj z) = conj (g₁ z) := by
  have hf : Differentiable ℂ (conj ∘ g₁ ∘ conj) := fun x => by
    have := (h₁.1 (conj x)).conj_conj
    rwa [Complex.conj_conj] at this
  have heq : g₂ = conj ∘ g₁ ∘ conj := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => h₂.1.analyticAt x) (fun x _ => hf.analyticAt x)
      (z₀ := (1 : ℂ)) ?_
    have : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw' : 0 < (conj w).re := by simpa using hw
    rw [h₂.2 w hw]
    simp only [Function.comp_apply]
    rw [h₁.2 (conj w) hw', map_mul, ← D_conj, Complex.conj_conj]
    congr 1
    by_cases h : π = π'
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, map_one]
  rw [heq]
  simp
end ArtinGaloisProofs.a4e
