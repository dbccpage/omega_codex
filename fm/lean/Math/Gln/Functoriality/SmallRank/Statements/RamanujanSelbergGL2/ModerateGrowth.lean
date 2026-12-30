import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
noncomputable section
namespace GT
variable {F : Type} [Field F] [NumberField F]
def jArch : GL (Fin 2) (InfiniteAdeleRing F) →* G F := emb ((NonUnitalRingHom.id _).prod 0)
def jAf : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) →* G F := emb ((0 : _ →ₙ+* InfiniteAdeleRing F).prod (.id _))
def height (h : GL (Fin 2) (InfiniteAdeleRing F)) : ℝ := ∑ w, ∑ a, ∑ b, (‖h.val a b w‖ + ‖h⁻¹.val a b w‖)
structure IsCuspMod (φ : G F → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin 2) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  cen : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (diag z z * g) = c * φ g
  lev : IsOpen {k | ∀ g, φ (g * jAf k) = φ g}
  mod : ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ h, ‖φ (g * jArch h)‖ ≤ C * height h ^ N
  cusp : ∀ (μ : Measure (Ad F)) [μ.IsAddHaarMeasure] (D : Set (Ad F)),
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ → ∀ g, ∫ x in D, φ (n x * g) ∂μ = 0
  ne : φ ≠ 0
variable (F)
def RamanujanMod : Prop := ∀ (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a : ℂ),
  IsCuspMod φ → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
  (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
    φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) →
  (∀ g, heckeT v ϖ φ g = a * φ g) → ‖a‖ ≤ 2 * √(Ideal.absNorm v.asIdeal)
def RamanujanAllMod : Prop := ∀ (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a : ℂ),
  IsCuspMod φ → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
  (∀ (x : v.adicCompletionIntegers F) g, φ (g * jFin v (n x.val)) = φ g) →
  (∀ g, heckeU v ϖ φ g = a * φ g) → ‖a‖ ≤ √(Ideal.absNorm v.asIdeal)
def SelbergRealMod : Prop := ∀ (φ : G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) (m : ℤ) (lam : ℂ),
  let j := jInf w (ringEquivRealOfIsReal hw)
  IsCuspMod φ → SmoothAt j φ → (∀ (θ : ℝ) g, φ (g * j (ex !![0, 1; -1, 0] θ)) = exp (m * θ * I) * φ g) →
  (∀ g, casimir (lie j) φ g = lam * φ g) →
  (∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x) ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ lam = k / 2 * (1 - k / 2)
def SelbergComplexMod : Prop := ∀ (φ : G F → ℂ) (w : InfinitePlace F) (hw : w.IsComplex) (lam : ℂ),
  let j := jInf w (ringEquivComplexOfIsComplex hw)
  IsCuspMod φ → SmoothAt j φ → (∀ g, casimir (lieHol j) φ g = lam * φ g) →
  ∃ (k : ℤ) (t : ℝ), lam = 1 / 4 - ((k / 2 + t * I) / 2) ^ 2 ∧ (∀ g, φ (g * j (-1)) = (-1) ^ k * φ g) ∧
    ((∀ κ : GL (Fin 2) ℂ, κ.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j κ) = φ g) → k = 0)
def MainMod : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
  RamanujanMod F ∧ RamanujanAllMod F ∧ SelbergRealMod F ∧ SelbergComplexMod F
end GT
