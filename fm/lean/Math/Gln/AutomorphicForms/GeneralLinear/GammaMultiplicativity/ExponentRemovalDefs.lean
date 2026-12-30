import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwoSidesDefs
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def lo {R : Type} [CommRing R] {i l n : ℕ} (h : i + l = n) (x : GL (Fin l) R) : GL (Fin n) R := h ▸ bl (1 : GL (Fin i) R) x
def ai {R : Type} [CommRing R] (n i : ℕ) (t : Rˣ) : GL (Fin n) R := dg fun j => if j.val = i then t else 1
def ls (a : ℤ → ℂ) : LaurentSeries ℂ := if h : BddBelow (Function.support a) then HahnSeries.ofSuppBddBelow a h else 0
def invGammaLaurentSeries (q : ℝ) (z : ℂ) : LaurentSeries ℂ := (1 - HahnSeries.single (-1) ((q * z)⁻¹)) * (1 - HahnSeries.single 1 z)⁻¹

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def sr (μ : Measure (v.adicCompletion k)) (R : ℝ) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (h : GL (Fin n) (v.adicCompletion k)) : LaurentSeries ℂ :=
  ls fun e => ((q v ^ ((e : ℝ) * (n + 1) / 2) : ℝ) : ℂ) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) f h
def NormalizedBlockRestriction {i l : ℕ} (h : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : GL (Fin l) (v.adicCompletion k) → ℂ :=
  fun x => ((‖(GeneralLinearGroup.det x).val‖ ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h x * g)
def ak (μ : Measure (v.adicCompletion k)) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) : ℂ :=
  (∫ x in {x : v.adicCompletion k | ‖x‖ = 1}, (if hx : x = 0 then 0 else F (ai n i (ϖ ^ j * Units.mk0 x hx) * g)) ∂μ) / (μ {x : v.adicCompletion k | ‖x‖ = 1}).toReal
def Evk (μ : Measure (v.adicCompletion k)) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (p : ℂ[X]) : Prop := ∀ g, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform p (ak v μ ϖ i F g) j = 0

structure ExponentRemovalStage [AdeleTopologyProperties k] (μ : Measure (v.adicCompletion k)) (f : Form k) (φ : G k f.n → ℂ) (c₀ : ℤ → ℂ) (i l : ℕ) (h : i + l = f.n) (α : List ℂ) (F : GL (Fin f.n) (v.adicCompletion k) → ℂ) (c : ℤ → ℂ) : Prop where
  len : α.length = i
  nz : (0 : ℂ) ∉ α
  ne : ∃ g, F g ≠ 0
  ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g
  tor : ∀ (t : Fin f.n → (v.adicCompletion k)ˣ) g, (∀ j, i ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin f.n, chU v α j (t j) * ((‖(t j).val‖ ^ (((f.n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g
  rel : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0
  ser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x
  bd : ∃ e₀ : ℤ, ∀ e < e₀, c e = 0
  gen : ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ls (fun e => ((q v ^ ((e : ℝ) * (f.n + 1) / 2) : ℝ) : ℂ) * c₀ e) = HahnSeries.single a C * (α.map (invGammaLaurentSeries (q v))).prod * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c e

end GeneralLinearForms.GammaMultiplicativity
