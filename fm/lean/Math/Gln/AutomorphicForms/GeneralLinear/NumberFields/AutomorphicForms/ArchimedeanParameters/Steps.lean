import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement

open NumberField Filter Complex RamanujanSelberg Matrix
open Automorphic (ind)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂ IsUnramifiedCharacterData)

abbrev eW (ζ : ℂ) : RealWeilGroup := FiniteCoverTheory.toWeil (expUnit₃ ζ)

def CompletedInductionHasShifts {K : Type} [Field K] [NumberField K] (γ : Sys K) (μ : Multiset ℂ) : Prop := (∀ x ∈ μ, 0 ≤ x.re) ∧ ∃ α, Nonempty (FiniteCoverTheory.Completion α μ) ∧
  ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → α p = inductionToRat γ v

structure RealPlace (M : Model) : Type 1 where
  ι : RealWeilGroup →ₜ* M.Z
  b : ∀ (K : Type) [Field K] [NumberField K], M.Z ⧸ M.H K ≃ (K →+* ℂ)
  named : ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K) l, M.Tr φ γ → HasIsobaricInfinitesimalCharacter₂ γ l → ∀ (x : M.Z) ζ, extend φ (x⁻¹ * ι (eW ζ) * x) = tx (l (b K x)) ζ
  gamma : ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∃ μ, FiniteCoverTheory.HasShifts (fun w => ind φ (ι w)) μ ∧ CompletedInductionHasShifts γ μ

namespace RealPlace
variable {M : Model} (P : RealPlace M)
structure Natural : Prop where
  comp : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] (g : K →+* E) (x y : M.Z),
    (∀ a, M.gal x (M.ε E (g a)) = M.gal y (M.ε K a)) → (P.b E x).comp g = P.b K y
  act : ∀ (K : Type) [Field K] [NumberField K] (x : M.Z) w, P.b K ↑(P.ι w * x) = (ac w).comp (P.b K x)
def Gives (A : ArchFamily) : Prop := ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), M.Tr φ γ → ∀ (x : M.Z) w, A (P.b K x) γ w = extend φ (x⁻¹ * P.ι w * x)
end RealPlace

def St_weil : Prop := (∀ w, ¬ Outer w ↔ ∃ ζ, w = eW ζ) ∧
  (∀ w ζ, Outer w → Outer (w * eW ζ) ∧ w⁻¹ * eW ζ * w = eW (conj ζ) ∧ (w * eW ζ) ^ 2 = eW (QuaternionForms.WeilReal.pos w + 2 * ζ.re + Real.pi * I)) ∧
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E], ∃ (s : (K →+* ℂ) → ℂ) (κ : Pl K → ℂ), Function.Injective s ∧
    (∀ τ, s (ComplexEmbedding.conjugate τ) = -conj (s τ)) ∧ Chr κ ∧ HasIsobaricInfinitesimalCharacter₂ (ch κ) (fun τ => {s τ}) ∧
    ∀ g : K →+* E, HasIsobaricInfinitesimalCharacter₂ (letI := g.toAlgebra; res E (ch κ)) fun τ => {s (τ.comp g)}
def St_shifts : Prop := ∀ (K : Type) [Field K] [NumberField K] (γ : Sys K) μ, (∀ μ', CompletedInductionHasShifts γ μ → CompletedInductionHasShifts γ μ' → μ = μ') ∧ (LocalRootRules K → IsWeaklyAutomorphic γ → Shifts γ μ → CompletedInductionHasShifts γ μ)
def St_real : Prop := St_usual → St_mean → AllWeakTransfers → (∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
    ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) →
  (∀ (K : Type) [Field K] [NumberField K], FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, Link.InfinitePlacesLabelled Λ ι) → ∃ M, Nonempty (RealPlace M)
def St_nat : Prop := St_weil → ∀ M (P : RealPlace M), AsaiModelHypotheses M → P.Natural
def St_arch : Prop := St_shifts → (∀ (K : Type) [Field K] [NumberField K], Link.CompletedRiemannHypothesisSystems K) → ∀ M (P : RealPlace M), AsaiModelHypotheses M → P.Natural →
  ∃ A : ArchFamily, P.Gives A ∧ ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))
def ArchimedeanParameterUniqueness : Prop := St_weil → St_shifts → (∀ (K : Type) [Field K] [NumberField K], LocalRootRules K) → ArchUnique
def St_exInf : Prop := ∀ M (P : RealPlace M) (A : ArchFamily), AsaiModelHypotheses M → P.Natural → P.Gives A → FunctorialInf A
def St_signs : Prop := (∀ (k : Type) [Field k] [NumberField k], Main.Unramified k) → ∀ (R : Family) (A : ArchFamily), Functorial R → FunctorialInf A → TensorInf R A ∧ AsaiInf R A

theorem glueArch (l12 : St_weil) (l13 : St_shifts) (l15 : St_nat) (l16 : St_arch) (l17 : ArchimedeanParameterUniqueness) (l18 : St_exInf) (l19 : St_signs)
    (ws : ∀ (K : Type) [Field K] [NumberField K], Link.CompletedRiemannHypothesisSystems K) (M : Model) (P : RealPlace M) (h : AsaiModelHypotheses M) (fu : Functorial M.fam) : EndArch :=
  have n := l15 l12 M P h
  have ⟨A, g, a⟩ := l16 l13 ws M P h n
  have e := l18 M P A h n g
  ⟨l17 l12 l13 fun K _ _ => (h.rules K).1, M.fam, A, h.isRec, a, fu, e, l19 (fun k _ _ g => ((M.ev k).1 g).2.2.2.1) M.fam A fu e⟩

end GeneralLinearForms.Twisted
