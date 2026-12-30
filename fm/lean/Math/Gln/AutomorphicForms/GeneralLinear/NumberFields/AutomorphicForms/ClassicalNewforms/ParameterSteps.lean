import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Different

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local (LG Means HasHalfIntegralWeights sp sm Has lr Family IsRec PlaceOf)
open GeneralLinearForms.EpsilonFactors₂ (HasRationalFunctionalEquation artin swanIntegral)
open QuaternionForms (WeilGroup spinChar)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)

abbrev Rep (Z : GaussianFoundations.Flow) (d : ℕ) := Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ
def sys (β : ℕ → Multiset ℂ) : SatakeSystemBackground.Sys ℚ := fun v => β (Ideal.absNorm v.asIdeal)
structure Base : Type 1 where
  Z : GaussianFoundations.Flow
  θ : Nat.Primes → Z
  ι : QuaternionForms.WeilReal →ₜ* Z
  j : ∀ p : Nat.Primes, LG p →ₜ* Z
  maps : ∃ κ S, EpsilonFactors₂.Maps θ ι j κ S
  cond : EpsilonFactors₂.RationalConductorFormula ι j
  gal : Z →ₜ* GalQ
  onto : Function.Surjective gal
  e : ∀ p : Nat.Primes, Qbar →ₐ[ℚ] PadicAlgCl p
  usual : ∀ p g, gal (j p g) = QuaternionForms.Weil.Numbers.res (e p) g.1
  form : ∀ κ N (χ : DirichletCharacter ℂ N) f b, IsEigen κ χ f b → ∃ ρ : Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧
    (∀ᶠ p in cofinite, (ρ (θ p)).1.charpoly.roots = roots χ b p) ∧ (N = 1 → ∀ s : Matrix.unitaryGroup (Fin 2) ℂ, s.1.det = 1 → s ∈ Set.range ρ)
  zeta : ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∀ᶠ p in cofinite, ∀ n ≥ 1,
    sm (SatakeSystemBackground.ch 1 : SatakeSystemBackground.Sys E) p n = if gal (θ p ^ n) ∈ E.fixingSubgroup then Module.finrank ℚ E else 0
  ind : ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (H : Subgroup Gal(E/ℚ)) (l : H →* ℂ) (F : Gal(E/ℚ) → ℂ),
    (∀ g, Nat.card H * F g = ∑ x : Gal(E/ℚ), if h : x⁻¹ * g * x ∈ H then l ⟨_, h⟩ else 0) → IsChar H.index (fun z => F (AlgEquiv.restrictNormalHom E (gal z))) ∧
      ∃ β μ ε, ∃ Q : ℕ, HasRationalFunctionalEquation β μ Q ε ∧ ∀ᶠ p in cofinite, ∀ n ≥ 1, F (AlgEquiv.restrictNormalHom E (gal (θ p ^ n))) = LanglandsGroupStatements.FunctorialLifts₂.ps n (β p)
  aut : MainTheorems₃.Result → ∀ d (ρ : Rep Z d) (β : ℕ → Multiset ℂ), (∀ᶠ p in cofinite, (ρ (θ p)).1.charpoly.roots = β p) →
    ∃ Y, Has Y (sys β) ∧ Y.rank = d ∧ ((ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) → Y.r = 1)
def St_base : Prop := Nonempty Base
def Semi {p : Nat.Primes} (F : LG p → ℂ) (β : Multiset ℂ) : Prop := HasHalfIntegralWeights (p : ℕ) β ∧ ∀ g (n : ℕ), WeilGroup.deg g.1 = n → F g = (β.map (sp (p : ℕ) n g.2)).sum
def St_semi : Prop := ∀ (p : Nat.Primes) d (F : LG p → ℂ) β, IsChar d F → (Semi F β ↔ Means F β ∧ (β.map (sp (p : ℕ) 0 1)).sum = d) ∧ (Semi F β → swanIntegral (WeilGroup.inertia p) F = 0)
def St_lower : Prop := ∀ (p : Nat.Primes) (e : Qbar →ₐ[ℚ] PadicAlgCl p) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E],
  let w := (AlgEquiv.restrictNormalHom E).comp (QuaternionForms.Weil.Numbers.res e); let G := lower (QuaternionForms.Weil.Numbers.place (e.comp E.val))
  (WeilGroup.inertia p).map w = G 0 ∧ ∀ d (F : LG p → ℂ) (h : Gal(E/ℚ) → ℝ), IsChar d F → (∀ τ ∈ WeilGroup.inertia p, (F 1 - F (τ, 1)).re = h (w τ)) →
    swanIntegral (WeilGroup.inertia p) F = ∑ᶠ i : ℕ, (∑ σ : G (i + 1), h σ) / Nat.card (G 0)
def St_rat : Prop := ∀ (p : Nat.Primes) d (F : LG p → ℂ), IsChar d F → ∃ x : ℚ, swanIntegral (WeilGroup.inertia p) F = x

namespace Base
variable (B : Base)
def Still (φ : B.Z → ℂ) : Prop := ∀ t, φ (B.Z.real t) = φ 1
def Data (φ : B.Z → ℂ) (β : ℕ → Multiset ℂ) (μ : Multiset ℂ) (a : ℕ → ℝ) (ε : ℂ) : Prop := (∀ᶠ p : Nat.Primes in cofinite, a p = 0) ∧
  HasRationalFunctionalEquation (β ·) μ (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p) ε ∧ FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ ∧ ∀ p, Means (φ ∘ B.j p) (β p) ∧ a p = artin (WeilGroup.inertia p) (φ ∘ B.j p) (β p)
def St_data : Prop := ∀ d φ β μ a ε, IsChar d φ → B.Data φ β μ a ε → (∀ᶠ p in cofinite, ∀ n : ℕ, φ (B.θ p ^ n) = LanglandsGroupStatements.FunctorialLifts₂.ps n (β p)) ∧
  (B.Still φ → (∀ μ', FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ' → μ' = μ) ∧ ∃ (r : ℕ), ∃ Λ n, ∫ g : B.Z.ker, φ g ∂GaussianFoundations.Zeros.haar B.Z = r ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
    GeneralLinearForms.B.LFunctionData.Ok ⟨(β ·), μ, .replicate r 0, √(∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p), Λ, n⟩ d)
def ofGal {E : IntermediateField ℚ Qbar} [IsGalois ℚ E] {d} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (z : B.Z) : ℂ := (r (AlgEquiv.restrictNormalHom E (B.gal z))).val.trace
def St_artin : Prop := ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] d (r : Gal(E/ℚ) →* GL (Fin d) ℂ), IsChar d (B.ofGal r) ∧ B.Still (B.ofGal r) ∧
  ∃ β μ a ε, IsArtin r β a ∧ B.Data (B.ofGal r) β μ (a ·) ε
def St_conj : Prop := ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) μ, FiniteCoverTheory.HasShifts (B.ofGal r ∘ B.ι) μ →
  (μ = {0, 0} ∨ μ = {0, 1} ∨ μ = {1, 1}) ∧ AtInfinity r (2 - 2 * μ.sum)
def St_match : Prop := LevelIsConductor ∧ ∀ κ N (χ : DirichletCharacter ℂ N) f b e ξ (ρ : Rep B.Z 2), Normal κ χ f b e ξ → (∀ᶠ p in cofinite, (ρ (B.θ p)).1.charpoly.roots = roots χ b p) →
  B.Data (fun z => (ρ z).1.trace) (roots χ b) (κ.shifts e 1) (N.factorization ·) (sign κ e ξ)
def St_sym : Prop := ∀ κ N f b e ξ (ρ : Rep B.Z 2) (m : ℕ) φ, Squarefree N → Normal κ (1 : DirichletCharacter ℂ N) f b e ξ →
  (∀ᶠ p in cofinite, (ρ (B.θ p)).1.charpoly.roots = roots (1 : DirichletCharacter ℂ N) b p) → IsChar (m + 1) φ → B.Still φ →
  (∀ z, (ρ z).1.det = 1 → φ z = (Polynomial.Chebyshev.S ℂ m).eval (ρ z).1.trace) → (∀ p : Nat.Primes, (p : ℕ) ∣ N → (p : ℕ) * b p ^ 2 = 1 ∧ ∀ c, φ (B.j p (1, c)) = spinChar m c) ∧
    ∃ ε, B.Data φ (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (m * N.factorization ·) ε
def St_pow : Prop := Powers ∧ NoQuarter ∧ ∀ κ N f b e ξ m, Squarefree N → Normal κ (1 : DirichletCharacter ℂ N) f b e ξ → ∃ σ : Rep B.Z (m + 1),
  (ModelCorollaries.Statement.IsIrreducible fun z => (σ z).1) ∧ ∀ᶠ p in cofinite, (σ (B.θ p)).1.charpoly.roots = sym m (roots (1 : DirichletCharacter ℂ N) b p)
end Base

def Adelic [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] (Y : RamanujanSelberg.RealIsobaricSum ℚ) (β : ℕ → Multiset ℂ) (Q : ℕ) : Prop := Has Y (sys β) ∧ lr (sys β) = sys β ∧ (∀ v, EpsilonFactors₂.cond Y v = Q.factorization (Ideal.absNorm v.asIdeal)) ∧
  ∀ (R : Family) (p : Nat.Primes) (t : ℚ →+* PadicAlgCl p), IsRec R → artin (EpsilonFactors₂.inert t) (R t (sys β)) (β p) = Q.factorization p
def St_auto : Prop := MainTheorems₃.Result → ∀ [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] κ N (χ : DirichletCharacter ℂ N) f b e ξ, Normal κ χ f b e ξ → (∃ Y, Adelic Y (roots χ b) N ∧ ξ = ∏ᶠ v, EpsilonFactors₂.root Y v) ∧
  (Squarefree N → χ = 1 → ∀ m ≥ 1, (∃ Λ, Complete (fun p => sym m (roots χ b p)) (κ.shifts e m) (N ^ m) (I ^ ⌊(κ.shifts e m).sum.re⌋ * ξ ^ m) Λ) ∧
    ∃ Y, Adelic Y (fun p => sym m (roots χ b p)) (N ^ m) ∧ Y.r = 1 ∧ ∀ v p, Ideal.absNorm v.asIdeal = p → EpsilonFactors₂.root Y v = if p ∣ N then (-√(p : ℝ) * b p) ^ m else 1)

end GeneralLinearForms.ClassicalNewforms
