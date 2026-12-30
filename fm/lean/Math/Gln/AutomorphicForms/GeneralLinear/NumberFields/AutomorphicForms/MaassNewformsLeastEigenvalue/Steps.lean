import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Statement
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry NormalisedPrincipalSeries IsUnitaryGL IsSelfDualMeasure Wf lam)
open GeneralLinearForms.JacquetFunctionals (dH vv ub sh1)
open GeneralLinearForms.ArchimedeanParameters (UniformInfinitePlaces jA IsArchimedeanParameterList HasPrincipalSeriesWhittakerModel IsClosedInvariantFormSpace)
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)

def Sph {n : ℕ} (L : List CharacterEntry) (e : ℕ) (s : GL (Fin n) ℝ → ℂ) : Prop := s ∈ NormalisedPrincipalSeries L ∧ ∀ o : GL (Fin n) ℝ, IsUnitaryGL o → s o = ((o.val.det : ℝ) : ℂ) ^ e
def Parity (n : ℕ) (L : List CharacterEntry) (e : ℕ) : Prop := ∀ i < n, (L.getD i 0).1 % 2 = e
def Apart (n : ℕ) (L : List CharacterEntry) (k : ℕ) : Prop := ∀ j < n, ∀ i < j, (L.getD i 0).2 + k ≠ (L.getD j 0).2
def St_cyc : Prop := ∀ (n : ℕ) (z : Fin n → ℂ) (U : Submodule ℂ (Fin n → ℂ)), (∀ i j, i < j → z i + 1 ≠ z j) → 1 ∈ U →
  (∀ c ∈ U, (fun a => z a * c a - ∑ b < a, c b) ∈ U) → U = ⊤
def St_proj : Prop := (∀ n L e, Parity n L e → ∃! s, Sph (n := n) L e s) ∧ ∀ m L e (U : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ)), Apart (m + 1) L 1 →
  (∀ f ∈ U, f ∈ NormalisedPrincipalSeries L ∧ ∀ a b, dH a b f ∈ U) → ∀ s ∈ U, Sph L e s → ∀ a b, vv a * ub b * s ∈ U
def St_mul : Prop := ∀ (μ : Measure ℝ) n L L' (Δ : GL (Fin n) ℝ → ℂ), IsSelfDualMeasure μ → JacquetFunctionals.Sm Δ → (∀ g u, Uni u → Δ (g * u) = Δ g) → (∀ f ∈ NormalisedPrincipalSeries L', Δ * f ∈ NormalisedPrincipalSeries L) →
  ∀ f ∈ NormalisedPrincipalSeries L', lam μ 1 L (Δ * f) = Δ (wl n) * lam μ 1 L' f
def St_down : Prop := ∀ (μ : Measure ℝ) m L e (s : GL (Fin (m + 1)) ℝ → ℂ), IsSelfDualMeasure μ → Sph L e s → Sph (sh1 L m (0, -2)) e (fun g => s g / JacquetFunctionals.nv g) ∧
  (Apart (m + 1) L 1 → Wf μ 1 L s = 0 → Wf μ 1 (sh1 L m (0, -2)) (fun g => s g / JacquetFunctionals.nv g) = 0)
def St_sph : Prop := ∀ (μ : Measure ℝ) n L e (s : GL (Fin n) ℝ → ℂ), IsSelfDualMeasure μ → Sph L e s → (∀ A, Apart n L (2 * A + 1)) → Wf μ 1 L s ≠ 0

structure Setup [AdeleTopologyProperties ℚ] {m : ℕ} (F : CuspEigenformOfRank ℚ m) where
  𝔠 : Pl ℚ →₀ ℕ
  b : Sys ℚ
  full : ∃ w, Full F 𝔠 b w
  f : ℕ
  β : ℕ → Multiset ℂ
  names : 0 < f ∧ (∀ p : ℕ, ¬ p.Prime → β p = 0) ∧ ∀ (p : ℕ) v, q v = p → f.factorization p = 𝔠 v ∧ β p = b v
  μ : Measure ℝ
  sd : IsSelfDualMeasure μ
  τ : ℚ →+* ℂ
  er : CompletionRealEquiv τ
  A : UniformInfinitePlaces ℚ ℝ (ℚ →+* ℂ)
  agree : ∀ n σ (e : CompletionRealEquiv σ), (jA A σ : GL (Fin n) ℝ →* G ℚ n) = infinitePlaceEmbedding _ e
  L : List CharacterEntry
  isL : IsArchimedeanParameterList μ A F.f fun _ => L
  mdl : ∃ M 𝒰, IsClosedInvariantFormSpace F.f M 𝒰 ∧ HasPrincipalSeriesWhittakerModel μ A 1 (fun _ => L) 𝒰
def cl {n : ℕ} {τ} (e : CompletionRealEquiv τ) (Φ : G ℚ n → ℂ) : GL (Fin n) ℝ → ℂ := LaplaceEigenvalues.sy fun x => Φ (infinitePlaceEmbedding _ e x)
def HasNewformLevel {m : ℕ} (N : ℕ) (Φ : G ℚ (m + 1) → ℂ) : Prop := ∀ (p : ℕ) v, q v = p → Newforms.Fix v (N.factorization p) Φ
namespace Setup
variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F)
def l : Multiset ℂ := (X.L : Multiset CharacterEntry).map Prod.snd
def Spherical : Prop := ∃ Φ ≠ 0, F.V Φ ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ X.er) Φ
def V (N : ℕ) : Set (G ℚ (m + 1) → ℂ) := {Φ | F.V Φ ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ X.er) Φ ∧ HasNewformLevel N Φ}
end Setup

def St_one : Prop := (∀ [AdeleTopologyProperties ℚ] m (F : CuspEigenformOfRank ℚ m), Nonempty (Setup F)) ∧ ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → (X.Spherical → ∃ e, Parity (m + 1) X.L e) ∧ ∀ e, Parity (m + 1) X.L e →
  ((∀ z ∈ X.l, z.re = 0) → X.Spherical) ∧ (X.Spherical → ∀ N ≠ 0, (X.f ∣ N → Set.finrank ℂ (X.V N) = dn (m + 1) (N / X.f)) ∧ ∀ Φ ∈ X.V N, (Φ ≠ 0 → X.f ∣ N) ∧
    InfAt (infinitePlaceEmbedding _ X.er) Φ X.l ∧ ∀ (t : ℝˣ) (o : GL (Fin (m + 1)) ℝ) g, 0 < t.val → IsUnitaryGL o → Φ (g * infinitePlaceEmbedding _ X.er (blockScalarDiagonal (m + 1) t * o)) = (t.val : ℂ) ^ X.l.sum * ((o.val.det : ℝ) : ℂ) ^ e * Φ g)
def St_shift : Prop := AdelicTransferComparison.Transfers → ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → (∀ z ∈ X.l, z.re = 0) → ∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε → μ = (X.L : Multiset CharacterEntry).map fun x => ((x.1 % 2 : ℤ) : ℂ) + x.2
def St_sa : Prop := ∀ m > 0, ∀ N (χ : DirichletCharacter ℂ N) M τ (e : CompletionRealEquiv τ) (Φ : G ℚ (m + 1) → ℂ), IsLevelFunctionWithCharacter χ M Φ → HasNewformLevel N Φ ∧ (Continuous Φ → cl e Φ = 0 → Φ = 0)
def CharacterParityCorrespondence : Prop := (∀ [AdeleTopologyProperties ℚ], ∀ m > 0, ∀ N ≠ 0, ∀ (χ : DirichletCharacter ℂ N) (M : (Ad ℚ)ˣ) τ (e : CompletionRealEquiv τ) (l : Multiset ℂ), (∀ v, pv v M.val = N) → l.card = m + 1 →
    Set.BijOn (cl e) {Φ | IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ HasNebentypusLevel χ Φ} (Space m χ l) ∧ FiniteDimensional ℂ (Submodule.span ℂ (Space m χ l))) ∧
  ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → X.Spherical → X.l.sum = 0 → ∀ N ≠ 0, X.f ∣ N → (∃ χ : DirichletCharacter ℂ N, HasDeterminantCharacter χ X.β) ∧
    (∀ χ : DirichletCharacter ℂ N, HasDeterminantCharacter χ X.β → ∀ p : ℕ, p.Prime → ¬ p ∣ N → (X.β p).prod = χ p) ∧ ∀ Φ ∈ X.V N,
    (∀ M : (Ad ℚ)ˣ, (∀ v, pv v M.val = N) → IsAdelicMaassFunction (infinitePlaceEmbedding _ X.er) M X.l Φ) ∧ (Φ ≠ 0 → ∀ χ : DirichletCharacter ℂ N, HasNebentypusLevel χ Φ ↔ HasDeterminantCharacter χ X.β) ∧
    ∀ e g, Parity (m + 1) X.L e → cl X.er Φ (blockScalarDiagonal 1 (-1) * g) = (-1) ^ e * cl X.er Φ g
def St_hecke : Prop := ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → X.Spherical → X.l.sum = 0 → ∀ N ≠ 0, X.f ∣ N → ∀ χ : DirichletCharacter ℂ N, HasDeterminantCharacter χ X.β → ∀ Φ ∈ X.V N, ∀ p : ℕ, p.Prime → ¬ p ∣ N / X.f →
  Roots χ p (X.β p) (cl X.er Φ) ∧ Tm χ p (cl X.er Φ) = (X.β p).esymm m • cl X.er Φ
def St_sum : Prop := AtkinLehner ∧ ∀ [AdeleTopologyProperties ℚ], ∀ m > 0, ∀ l x,
  letI P := fun (F : CuspEigenformOfRank ℚ m) (X : Setup F) => X.Spherical ∧ X.l = l ∧ l.sum = 0 ∧ X.f = x.f ∧ X.β = x.β ∧ Parity (m + 1) X.L x.e
  (IsSystem m l x → ∃ F X, P F X ∧ ∀ τ, HasInfinitesimalCharacter τ F.φ l) ∧ ∀ F X, P F X → IsSystem m l x
def St_lap : Prop := AdelicTransferComparison.Transfers → Equations ∧ ∀ m > 0, ∀ N (φ : GL (Fin (m + 1)) ℝ → ℂ), LapFn N (bottom m) φ ↔ MaassFn N (Multiset.replicate (m + 1) 0) φ
def St_lower : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E] d (r : Gal(E/K) →* GL (Fin d) ℂ) (p : Nat.Primes)
  (t : E →+* PadicAlgCl p) P (Θ : Local.LG p → ℂ), Local.PlaceOf t P → (∀ g σ, (∀ x, t (σ x) = g.1 • t x) → Θ g = (r σ).val.trace) →
    EpsilonFactors₂.swanIntegral (EpsilonFactors₂.inert (t.comp (algebraMap K E))) Θ + d - Module.finrank ℂ (fixed r P 0) = exponent r P
def St_artin : Prop := AdelicTransferComparison.Transfers → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] m, ZeroAtLevel K m ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E]
  (r : Gal(E/K) →* unitaryGroup (Fin (m + 1)) ℂ) (F : CuspEigenformOfRank K m) 𝔠 β w, Full F 𝔠 β w → (∀ᶠ v in cofinite, LanglandsGroupStatements.Fits r v (β v)) → IsArtin (Unitary.toUnits.comp r) 𝔠 β
def St_conj : Prop := AdelicTransferComparison.Transfers → (∀ m > 0, BottomAtLevel m) ∧ ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → X.l = Multiset.replicate (m + 1) 0 → ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ), IsArtin r X.𝔠 X.b → ClassicalNewforms.AtInfinity r (X.L.map fun x => (-1 : ℂ) ^ x.1).sum
def St_free : Prop := AdelicTransferComparison.Transfers → Strict

end GeneralLinearForms.Least
