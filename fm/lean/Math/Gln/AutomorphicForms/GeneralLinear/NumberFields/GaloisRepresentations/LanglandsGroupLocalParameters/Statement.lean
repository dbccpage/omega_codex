import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Statement
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs

open NumberField RamanujanSelberg
open GaussianFoundations.Lie (S3)
open scoped ComplexConjugate

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Twisted LocalLanglandsTheory

def LocalParameterCompatibility (D : LocalLanglandsTheory.Datum) : Prop := ∃ i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p, (∀ p (a : 𝓞 Qb), a ∈ D.P p ↔ ‖i p a‖ < 1) ∧
  ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) (n : ℕ) (ρ : D.Z → Mat n) (Y : RealIsobaricSum K) (γ : Sys K), D.Attached ε ρ Y → Has Y γ → ∀ x : D.Z,
    (∀ R : Family, IsRec R → ∀ (p : Nat.Primes) (g : LG p) (σ : GQ), (∀ a, σ (ε a) = ε a) → (∀ a, i p (D.gal x (σ a)) = g.1 • i p (D.gal x a)) →
      R (((i p).comp (D.gal x : Qb →+* Qb)).comp ε) γ g = conj (ρ (D.loc p x σ (S3.equivSU2 g.2))).trace) ∧
    ∀ A : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ, IsArch A → ∀ (u : ℂˣ) (w : RealWeilGroup),
      (w.1.1 = (conj (u : ℂ) : ℂ) → A (D.emb ε x) γ w = conj (ρ (x⁻¹ * D.ι u * x)).trace) ∧
      (w.1.1 = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ) → D.H ε (x⁻¹ * D.j * x) → A (D.emb ε x) γ w = conj (ρ (x⁻¹ * (D.j * D.ι u) * x)).trace)

def Tied : Prop := ∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalParameterCompatibility D

end GeneralLinearForms.Langlands
