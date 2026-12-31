import Mathlib
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain Filter Topology Complex
open NumberField.InfinitePlace.Completion
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F))
def q : ℕ := Ideal.absNorm v.asIdeal
abbrev minEq : WeierstrassCurve (v.adicCompletion F) :=
  (W.baseChange (v.adicCompletion F)).minimal (v.adicCompletionIntegers F)
def Good : Prop := (minEq W v).HasGoodReduction (v.adicCompletionIntegers F)
def a : ℤ := q v + 1 - Nat.card ((minEq W v).reduction (v.adicCompletionIntegers F)).toAffine.Point

def IsLowestWeightTwoAt (φ : GT.G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) : Prop :=
  let j := GT.jInf w (ringEquivRealOfIsReal hw)
  GT.SmoothAt j φ ∧ (∀ (θ : ℝ) g, φ (g * j (GT.ex !![0, 1; -1, 0] θ)) = exp (2 * θ * I) * φ g) ∧
    ∀ g, GT.casimir (GT.lie j) φ g = 0
def IsModular : Prop := ∃ φ : GT.G F → ℂ, GT.IsCusp φ ∧ (∀ z g, φ (GT.diag z z * g) = φ g) ∧
  (∀ w hw, IsLowestWeightTwoAt φ w hw) ∧ (∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g}) ∧
  ∀ v, Good W v → (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
      φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) ∧
    ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → ∀ g, GT.heckeT v ϖ φ g = a W v * φ g
def HasseWeil : Prop :=
  (∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∉ S, Good W v) → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      (1 - a W v * (q v.1 : ℂ) ^ (-s) + (q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) (L s)) ∧
  ∃ L : ℂ → ℂ, Meromorphic L ∧ DifferentiableOn ℂ L {s | s.re ≠ 0} ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s
def IsOfCMType : Prop := ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), Module.finrank F K = 2 ∧
  {v | (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime ∧ a W v ≠ 0}.Finite
def SatoTate : Prop := ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 →
  Tendsto (fun X : ℕ => ({v | q v ≤ X ∧ Good W v ∧ (a W v : ℝ) / √(q v) ∈ Set.Icc α β}.ncard : ℝ) /
    ({v : HeightOneSpectrum (𝓞 F) | q v ≤ X}.ncard : ℝ)) atTop (𝓝 (∫ x in α..β, 1 / (2 * Real.pi) * √(4 - x ^ 2)))

def Main : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  IsModular W ∧ HasseWeil W ∧ (¬ IsOfCMType W → SatoTate W)
end TotallyRealModularity
