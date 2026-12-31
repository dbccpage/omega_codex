import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace GT
def LocalEmbeddingComponents : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : Fin 2),
  (∀ v k, ((jFin (F := F) v k).val a b).1 = (1 : Matrix _ _ _) a b ∧ ((jFin v k).val a b).2 v = k.val a b ∧
    ∀ u, u ≠ v → ((jFin v k).val a b).2 u = (1 : Matrix _ _ _) a b) ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) h,
    ((jInf w e h).val a b).2 = (1 : Matrix _ _ _) a b ∧ e (((jInf w e h).val a b).1 w) = h.val a b ∧
    ∀ u, u ≠ w → ((jInf w e h).val a b).1 u = (1 : Matrix _ _ _) a b
def SanDom : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ (μ : Measure (Ad F)) (D : Set (Ad F)), μ.IsAddHaarMeasure ∧
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ) ∧
  ∀ (μ μ' : Measure (Ad F)) [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (D D' : Set (Ad F)),
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D' μ' → 0 < μ D ∧ μ D < ⊤ ∧
    ∀ f : Ad F → ℂ, Continuous f → (∀ (a : F) x, f (algebraMap F _ a + x) = f x) →
      ∫ x in D, f x ∂μ = 0 → ∫ x in D', f x ∂μ' = 0
def SanConst : Prop := ∀ (F : Type) [Field F] [NumberField F] (χ : (Ad F)ˣ → ℂ),
  ¬ IsCusp fun g : G F => χ (GeneralLinearGroup.det g)
def SanHecke : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) ϖ (φ : G F → ℂ) g (α β : ℂ),
  let r : ℂ := (√(Ideal.absNorm v.asIdeal) : ℝ)
  (∀ x, φ (g * jFin v (n x * diag ϖ 1)) = α / r * φ g) → φ (g * jFin v (diag 1 ϖ)) = β * r * φ g →
  heckeU v ϖ φ g = r * α * φ g ∧ heckeT v ϖ φ g = r * (α + β) * φ g
def CasimirPrincipalSeriesReal : Prop := ∀ (s₁ s₂ : ℂ) (f : GL (Fin 2) ℝ → ℂ), SmoothAt (.id _) f →
  (∀ (x : ℝ) (a d : ℝˣ) g, 0 < a.val → 0 < d.val →
    f (n x * diag a d * g) = (a.val : ℂ) ^ (s₁ + 1 / 2) * (d.val : ℂ) ^ (s₂ - 1 / 2) * f g) →
  ∀ g, casimir (lie (.id _)) f g = (1 / 4 - ((s₁ - s₂) / 2) ^ 2) * f g
def CasimirPrincipalSeriesComplex : Prop := ∀ (p₁ q₁ p₂ q₂ : ℂ) (f : GL (Fin 2) ℂ → ℂ), SmoothAt (.id _) f →
  (∀ (x ζ ξ : ℂ) g, f (n x * diag (Units.mk0 _ (exp_ne_zero ζ)) (Units.mk0 _ (exp_ne_zero ξ)) * g) =
    exp ((p₁ + 1 / 2) * ζ + (q₁ + 1 / 2) * star ζ + (p₂ - 1 / 2) * ξ + (q₂ - 1 / 2) * star ξ) * f g) →
  ∀ g, casimir (lieHol (.id _)) f g = (1 / 4 - ((p₁ - p₂) / 2) ^ 2) * f g
def ExpEqRotation : Prop := ∀ θ : ℝ, (ex !![(0 : ℝ), 1; -1, 0] θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
def CuspFormsExist : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    ∃ (φ : G F → ℂ) (a : ℂ), IsCusp φ ∧ (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
      φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) ∧ ∀ g, heckeT v ϖ φ g = a * φ g) ∧
  (∀ (w : InfinitePlace F) (hw : w.IsReal), let j := jInf w (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    ∃ (φ : G F → ℂ) (m : ℤ) (lam : ℂ), IsCusp φ ∧ SmoothAt j φ ∧
      (∀ (θ : ℝ) g, φ (g * j (ex !![0, 1; -1, 0] θ)) = exp (m * θ * I) * φ g) ∧ ∀ g, casimir (lie j) φ g = lam * φ g) ∧
  ∀ (w : InfinitePlace F) (hw : w.IsComplex), let j := jInf w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
    ∃ (φ : G F → ℂ) (lam : ℂ), IsCusp φ ∧ SmoothAt j φ ∧ ∀ g, casimir (lieHol j) φ g = lam * φ g
end GT
