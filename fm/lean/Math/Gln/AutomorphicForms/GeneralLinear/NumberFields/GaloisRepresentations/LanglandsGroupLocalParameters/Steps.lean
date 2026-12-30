import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers (place res)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped ComplexConjugate

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

def Unique (M : Model) : Prop := ∀ (K : Type) [Field K] [NumberField K] φ ψ (γ : Sys K), M.Tr φ γ → M.Tr ψ γ → φ = ψ

def St_deg : Prop := ∀ (p : Nat.Primes) (ι : Qbar →ₐ[ℚ] PadicAlgCl p), Function.Injective (res ι) ∧
  (∀ (f : ℕ) σ (m : ℤ), 0 < f → (LocalLanglandsTheory.Deg (place ι) ((p : ℕ) ^ f) σ m ↔ ∃ w, WeilGroup.deg w = f * m ∧ res ι w = σ)) ∧
  ∀ U ∈ 𝓝 (1 : WeilGroup p), ∃ A : Finset Qbar, ∀ w, WeilGroup.deg w = 0 → (∀ a ∈ A, res ι w a = a) → w ∈ U
def St_emb : Prop := ∀ M (P : RealPlace M), P.Natural → ∃ e : Qbar →+* ℂ,
  (∀ (K : Type) [Field K] [NumberField K] (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a))) ∧ ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)
def St_real : Prop := St_usual → St_mean → AllWeakTransfers → (∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
    ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) →
  (∀ (K : Type) [Field K] [NumberField K], FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, Link.InfinitePlacesLabelled Λ ι) → ∃ M, Nonempty (RealPlace M) ∧ Unique M
noncomputable def pair (Q : ℝ) (z : ℂ) : ℂ × ℕ := (z / ‖z‖, ⌊-2 * Real.logb Q ‖z‖⌋₊)
def St_factor : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) (v : Pl K) (F : LG p → ℂ) (β : Multiset ℂ), HasArtinLFactor t v F β →
  (∀ y ∈ β.map (pair (q v)), ‖y.1‖ = 1) ∧ (∀ s, LocalLanglandsTheory.euler (q v) (β.map (pair (q v))) s = eulerFactorPolynomial β (qs v s)) ∧
  ∀ (n : ℕ) (π : LG p → LocalLanglandsTheory.Mat n), IsOpen (CompletionLanglandsSubgroup t : Set (LG p)) → (∀ g ∈ CompletionLanglandsSubgroup t, ∀ h ∈ CompletionLanglandsSubgroup t, π (g * h) = π g * π h) → (∀ g ∈ CompletionLanglandsSubgroup t, (π g)ᴴ * π g = 1) → ContinuousOn π (CompletionLanglandsSubgroup t) →
    (∀ g ∈ CompletionLanglandsSubgroup t, F g = conj (π g).trace) → ∀ E : LocalLanglandsTheory.Mat n, Eᴴ = E → E * E = E →
    (∀ X : LocalLanglandsTheory.Mat n, E * X = X ↔ ∀ τ : WeilGroup p, WeilGroup.deg τ = 0 → (τ, 1) ∈ CompletionLanglandsSubgroup t → π (τ, 1) * X = X) →
    ∀ g ∈ CompletionLanglandsSubgroup t, ∀ (m : ℕ) (z : ℂ), WeilGroup.deg g.1 = primeDegreeK v * (-(m + 1 : ℕ) : ℤ) → (S3.equivSU2 g.2).val = !![z, 0; 0, conj z] →
      (π g * E).trace = ((β.map (pair (q v))).map fun y => y.1 ^ (m + 1) * ∑ i ∈ Finset.range (y.2 + 1), z ^ i * conj z ^ (y.2 - i)).sum
def St_signs : Prop := ∀ χ μ, FiniteCoverTheory.HasShifts χ μ → ∀ w, Outer w → conj (χ w) = (μ.map fun y => exp ((Real.pi * y.re + QuaternionForms.WeilReal.pos w * y.im : ℝ) * I)).sum
def St_artin : Prop := ∀ (M : Model) (A : ArchFamily) (K : Type) [Field K] [NumberField K], AsaiModelHypotheses M → Unique M → MainTheorems₃.HasArtin M.fam A K → ∀ φ (γ : Sys K) Y, M.Tr φ γ → Has Y γ →
  Y.r = 1 → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (Multiset.replicate Y.rank 0)) → ∃ B : Finset Qbar, ∀ u : M.H K, (∀ a ∈ B, M.gal u a = a) → φ u = φ 1

end GeneralLinearForms.Langlands
