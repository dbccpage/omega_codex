import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
open NumberField Matrix Complex
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def twistedRationalEmbedding (c : UnitarySimilitudeSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : c.D.V := c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y)
def trS (c : UnitarySimilitudeSetting F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : ℚ := Algebra.trace ℚ F (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')))
structure Pres (c : UnitarySimilitudeSetting F) {i : MiddleDegreeVanishing.SG.Lev c.D} (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ)
    (x : GUa F) (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V) (q : ℚ) : Prop where
  exp : UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex
  bij : Function.Bijective K
  ker : ∀ y, ex (K (archimedeanEmbeddingVector₂ y)) = 0 ↔ twistedRationalEmbedding c x y ∈ c.D.Λ
  onto : ∀ v, ex v = 0 → ∃ y, K (archimedeanEmbeddingVector₂ y) = v
  lin : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F), ex (K (archimedeanEmbeddingVector₂ fun j => (c.eO b : F) * y j)) = UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K (archimedeanEmbeddingVector₂ y)))
  P : ∀ j y, twistedRationalEmbedding c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → (ex (K (archimedeanEmbeddingVector₂ y))).1 = (o.u.P j).1
  Q : ∀ s y, twistedRationalEmbedding c x y - i.x s ∈ c.D.Λ → (ex (K (archimedeanEmbeddingVector₂ y))).1 = (o.Q s).1
  weil : ∀ (m : ℕ) y y', 0 < m → m • twistedRationalEmbedding c x y ∈ c.D.Λ → m • twistedRationalEmbedding c x y' ∈ c.D.Λ →
    UnitaryShimuraModels.Lvc.W o.X o.u.pol m (ex (K (archimedeanEmbeddingVector₂ y))) (ex (K (archimedeanEmbeddingVector₂ y')))
      (Complex.exp (2 * π * I * ((m * (q * trS c y y') : ℚ) : ℂ)))
def PresOf : Prop := ∃ s : ℚ, s ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F)
  (i : MiddleDegreeVanishing.SG.Lev c.D) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (d : o.X.Lie)
  (ex : d.V →+ o.X.P ℂ), UniformisedCompactification.IsNeg Z → IsUniformisedBy₄ c p Z x → MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
  ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • K u)
def PresCmp : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ) (x x' : GUa F) K K' (q q' : ℚ),
  Pres c o d ex x K q → Pres c o d ex x' K' q' → 0 < q * q' →
  ∃ γ ∈ GUq F, ∃ δ ∈ i.K, x.1 = rationalToAdelicGL₆ γ * x'.1 * (c.eG δ).1 ∧
    ∀ u, K (fun w => γ.val.map w.embedding *ᵥ u w) = K' u
end MiddleDegreeVanishing
