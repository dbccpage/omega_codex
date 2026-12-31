import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.ConductorStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Statement

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms
open GeneralLinearForms.LanglandsGroupStatements (IsIrreducible)

section
variable {m N : ℕ} (χ : DirichletCharacter ℂ N)
def anti {n : ℕ} (C : Fin n → Fin n → ℕ) (a b : Fin n) : ℕ := C b.rev a.rev
def HeckeOperatorOfDeterminant (k : ℕ) (φ : GL (Fin (m + 1)) ℝ → ℂ) (g : GL (Fin (m + 1)) ℝ) : ℂ :=
  ((√k : ℝ) : ℂ)⁻¹ ^ m * ∑ C ∈ HermiteNormalForms (m + 1) k, χ (C 0 0) * φ ((realGLOfMatrix (anti C))⁻¹ * g)
def Roots (p : ℕ) (b : Multiset ℂ) (φ : GL (Fin (m + 1)) ℝ → ℂ) : Prop := ∃ c, IsInverseEulerSeries c b ∧ ∀ j, HeckeOperatorOfDeterminant χ (p ^ j) φ = c j • φ
def HasDeterminantCharacter (β : ℕ → Multiset ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → (β p).prod = χ p
variable (m)
def Space (l : Multiset ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ | φ = 0 ∨ IsMaassCuspFormGammaZero χ l φ}
def HeckeEigenpart (l : Multiset ℂ) (β : ℕ → Multiset ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ ∈ Space m χ l | ∀ᶠ p : ℕ in atTop, p.Prime → Roots χ p (β p) φ}
def Eigenspace (c : ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ | φ = 0 ∨ LapFn N c φ ∧ ∀ γ : SpecialLinearGroup (Fin (m + 1)) ℤ,
  (∀ b : Fin m, (N : ℤ) ∣ γ.val (Fin.last m) b.castSucc) → ∀ g, φ (integralToRealGL γ * g) = χ (γ.val (Fin.last m) (Fin.last m) : ℤ) * φ g}
end

structure Data where
  f : ℕ
  e : ℕ
  β : ℕ → Multiset ℂ
  pos : 0 < f
  le : e ≤ 1
  off : ∀ p : ℕ, ¬ p.Prime → β p = 0
structure IsSystem (m : ℕ) (l : Multiset ℂ) (x : Data) : Prop where
  roots : ∀ p : ℕ, p.Prime → 0 ∉ x.β p ∧ (x.β p).card ≤ m + 1 ∧ ((x.β p).card = m + 1 ↔ ¬ p ∣ x.f)
  char : ∃ χ : DirichletCharacter ℂ x.f, HasDeterminantCharacter χ x.β
  dim : ∀ N ≠ 0, ∀ χ : DirichletCharacter ℂ N, Set.finrank ℂ (HeckeEigenpart m χ l x.β) = if x.f ∣ N ∧ HasDeterminantCharacter χ x.β then dn (m + 1) (N / x.f) else 0
  eigen : ∀ N ≠ 0, ∀ χ : DirichletCharacter ℂ N, ∀ φ ∈ HeckeEigenpart m χ l x.β, (∀ g, φ (blockScalarDiagonal 1 (-1) * g) = (-1) ^ x.e * φ g) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ N / x.f → Roots χ p (x.β p) φ ∧ Tm χ p φ = (x.β p).esymm m • φ
def AtkinLehner : Prop := ∀ m > 0, ∀ N ≠ 0, ∀ (χ : DirichletCharacter ℂ N) l, ∃ (U : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ)) (S : Finset Data),
  (U : Set _) = Space m χ l ∧ FiniteDimensional ℂ U ∧ (∀ x, x ∈ S ↔ IsSystem m l x ∧ x.f ∣ N ∧ HasDeterminantCharacter χ x.β) ∧
  U = Submodule.span ℂ (⋃ x ∈ S, HeckeEigenpart m χ l x.β) ∧ Module.finrank ℂ U = ∑ x ∈ S, dn (m + 1) (N / x.f)
def Equations : Prop := ∀ m > 0, ∀ l x, IsSystem m l x → ∃ ε Λ, ClassicalNewforms.Complete x.β (l.map ((x.e : ℂ) + ·)) x.f ε Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2

section
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {d : ℕ} (r : Gal(E/K) →* GL (Fin d) ℂ)
variable (K) in
def lower (P : Pl E) (i : ℕ) : Subgroup Gal(E/K) := (P.asIdeal ^ (i + 1)).inertia Gal(E/K)
def fixed (P : Pl E) (i : ℕ) : Submodule ℂ (Fin d → ℂ) := ⨅ σ ∈ lower K P i, LinearMap.ker ((r σ).val - 1).toLin'
def exponent (P : Pl E) : ℚ := ∑ᶠ i : ℕ, (Nat.card (lower K P i) : ℚ) / Nat.card (lower K P 0) * (d - Module.finrank ℂ (fixed r P i))
def IsArtin (𝔠 : Pl K →₀ ℕ) (β : Sys K) : Prop := ∀ P : Pl E, exponent r P = 𝔠 (P.under (𝓞 K)) ∧
  ∀ σ : Gal(E/K), (∀ x : 𝓞 E, σ • x - x ^ Ideal.absNorm (P.under (𝓞 K)).asIdeal ∈ P.asIdeal) →
    ∃ h : ∀ w ∈ fixed r P 0, (r σ).val.toLin' w ∈ fixed r P 0, ((r σ).val.toLin'.restrict h).charpoly.roots = β (P.under (𝓞 K))
end
structure ZeroAtLevel (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (m : ℕ) : Prop where
  toArtin (F : Newforms.CuspEigenformOfRank K m) : (∀ τ, HasInfinitesimalCharacter τ F.φ (Multiset.replicate (m + 1) 0)) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
    (r : Gal(E/K) →* GL (Fin (m + 1)) ℂ), IsIrreducible r ∧ ∃ 𝔠 β w, Newforms.Full F 𝔠 β w ∧ IsArtin r 𝔠 β
  ofArtin (E : Type) [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E] (r : Gal(E/K) →* GL (Fin (m + 1)) ℂ) : IsIrreducible r →
    ∃ F : Newforms.CuspEigenformOfRank K m, (∀ τ, HasInfinitesimalCharacter τ F.φ (Multiset.replicate (m + 1) 0)) ∧ ∃ 𝔠 β w, Newforms.Full F 𝔠 β w ∧ IsArtin r 𝔠 β

def bottom (m : ℕ) : ℝ := (((m : ℝ) + 1) ^ 3 - (m + 1)) / 24
def Belongs {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (x : Data) : Prop :=
  ClassicalNewforms.IsArtin r x.β (fun p => x.f.factorization p) ∧ ClassicalNewforms.AtInfinity r ((-1) ^ x.e * d)
structure BottomAtLevel (m : ℕ) : Prop where
  space : ∀ N (χ : DirichletCharacter ℂ N), Eigenspace m χ (bottom m) = Space m χ (Multiset.replicate (m + 1) 0)
  system (x) : IsSystem m (Multiset.replicate (m + 1) 0) x ↔
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ), IsIrreducible r ∧ Belongs r x
  data (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ) (e : ℕ) : IsIrreducible r → ClassicalNewforms.AtInfinity r ((-1) ^ e * (m + 1)) → ∃ x, Belongs r x
def Strict : Prop := ∀ m > 0, ∀ N, Squarefree N → ∀ c, ∀ φ ∈ Eigenspace m (1 : DirichletCharacter ℂ N) c, φ ≠ 0 → ∃ x : ℝ, c = x ∧ bottom m < x

def Result : Prop := AtkinLehner ∧ (AdelicTransferComparison.Transfers →
  Equations ∧ (∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] m, ZeroAtLevel K m) ∧ (∀ m > 0, BottomAtLevel m) ∧ Strict)

end GeneralLinearForms.Least
