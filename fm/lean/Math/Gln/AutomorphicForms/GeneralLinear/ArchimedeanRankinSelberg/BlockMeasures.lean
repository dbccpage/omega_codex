import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

section
variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ}
def bq (a : Mx i 𝕜) (b : Fin i → Fin l → 𝕜) (c : Fin l → Fin i → 𝕜) (d : Mx l 𝕜) : Mx (i + l) 𝕜 :=
  of.symm (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of a) (of b) (of c) (of d)))
def cL (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (v : Fin l → Fin i → 𝕜) (m₂ : Mx l 𝕜) : Mx (i + l) 𝕜 := of.symm (bm m₁ u m₂ * (lo v).val)
def cR (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (v : Fin l → Fin i → 𝕜) (m₂ : Mx l 𝕜) : Mx (i + l) 𝕜 := of.symm ((lo v)⁻¹.val * bm m₁ u m₂)
def IsContinuousRapidlyDecreasing₂ {E : Type} [NormedAddCommGroup E] (X : E → ℂ) : Prop := Continuous X ∧ ∀ N : ℕ, ∃ C, ∀ x, ‖X x‖ * (1 + ‖x‖) ^ N ≤ C
def HasModerateGrowthTwoVariables (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) : Prop := Continuous (fun p : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => θ p.1 p.2) ∧
  ∃ (r : ℕ) (B : ℝ), ∀ m₁ m₂ (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C m₁ → HasEntriesBoundedBy C m₂ → ‖θ m₁ m₂‖ ≤ B * C ^ r
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def fourBlockMeasure (i l : ℕ) : Measure (Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜) :=
  (muM μ i i).prod ((muM μ i l).prod ((muM μ l i).prod (muM μ l l)))
def Fr {p q : ℕ} (G : (Fin p → Fin q → 𝕜) → ℂ) (b : Fin q → Fin p → 𝕜) : ℂ := ∫ c, G c * ek (of c * of b).trace ∂muM μ p q
def FirstBlockFourierTransform (X : Mx i 𝕜 × Mx l 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) : ℂ := MatrixFourierTransform₂ μ (fun m => X (m, p.2)) p.1
def BlockPairFourierTransform (X : Mx i 𝕜 × Mx l 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) : ℂ := MatrixFourierTransform₂ μ (fun m => FirstBlockFourierTransform μ X (p.1, m)) p.2
def IntegrableOnGLProduct (F : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) : Prop := Integrable (fun p : Mx i 𝕜 × Mx l 𝕜 =>
  ex0 (fun m₁ => ex0 (fun m₂ => F m₁ m₂) p.2) p.1 / ((md (of p.1).det ^ i * md (of p.2).det ^ l : ℝ) : ℂ)) ((muM μ i i).prod (muM μ l l))
end

def St_lin : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n l : ℕ, (∀ᵐ x ∂muM μ n n, IsUnit (of x)) ∧
  MeasurePreserving (fun (x : Fin n → Fin l → 𝕜) a b => x b a) (muM μ n l) (muM μ l n) ∧
  (∀ g : GL (Fin n) 𝕜, (muM μ n l).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal ((md g.val.det)⁻¹ ^ l) • muM μ n l) ∧
  ∀ g : GL (Fin l) 𝕜, (muM μ n l).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal ((md g.val.det)⁻¹ ^ n) • muM μ n l
def GroupIntegralTranslationInvariant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (F : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜),
  GeneralLinearIntegral μ (fun x => F (g * x)) = GeneralLinearIntegral μ F ∧ GeneralLinearIntegral μ (fun x => F (x * g)) = GeneralLinearIntegral μ F ∧ (IGc μ (fun x => F (g * x)) ↔ IGc μ F) ∧ (IGc μ (fun x => F (x * g)) ↔ IGc μ F)
def FourBlockAssemblyMeasure : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ i l : ℕ,
  (∃ e : (Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜) ≃L[ℝ] Mx (i + l) 𝕜, ∀ p, e p = bq p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  MeasurePreserving (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => bq p.1 p.2.1 p.2.2.1 p.2.2.2) (fourBlockMeasure μ i l) (muM μ (i + l) (i + l))
def OpenCellBlockIdentities : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (i l : ℕ) (u : Fin i → Fin l → 𝕜) (v : Fin l → Fin i → 𝕜),
  (∀ (m₁ : Mx i 𝕜) (m₂ : Mx l 𝕜), cL m₁ u v m₂ = bq (of.symm (of m₁ + of u * of v)) u (of.symm (of m₂ * of v)) m₂ ∧
    cR m₁ u v m₂ = bq m₁ u (of.symm (-(of v * of m₁))) (of.symm (of m₂ - of v * of u)) ∧
    (of (cL m₁ u v m₂)).det = (of m₁).det * (of m₂).det ∧ (of (cR m₁ u v m₂)).det = (of m₁).det * (of m₂).det) ∧
  ∀ (m₁ : GL (Fin i) 𝕜) (m₂ : GL (Fin l) 𝕜), of (cL m₁.val u v m₂.val) = (hi (of.symm (of u * m₂⁻¹.val)) * bl m₁ m₂ * lo v).val ∧
    of (cR m₁.val u v m₂.val) = (hi (of.symm (-(m₁⁻¹.val * of u))) * bl m₁⁻¹ m₂⁻¹ * lo v)⁻¹.val ∧ dt (bl m₁ m₂) = dt m₁ * dt m₂ ∧ dt (lo v) = 1 ∧ dt (hi u) = 1
def St_cell : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ i l : ℕ,
  ((fourBlockMeasure μ i l).withDensity fun p => ENNReal.ofReal (md (of p.2.2.2).det ^ i)).map (fun p => cL p.1 p.2.1 p.2.2.1 p.2.2.2) = muM μ (i + l) (i + l) ∧
  ((fourBlockMeasure μ i l).withDensity fun p => ENNReal.ofReal (md (of p.1).det ^ l)).map (fun p => cR p.1 p.2.1 p.2.2.1 p.2.2.2) = muM μ (i + l) (i + l)
def GroupIntegralOpenCellFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i l : ℕ) (Ψ : Mx (i + l) 𝕜 → ℂ) (G : GL (Fin (i + l)) 𝕜 → ℂ), (∀ u g, G (hi u * g) = G g) →
  (IGc μ (fun x => Ψ x.val * G x) → GeneralLinearIntegral μ (fun x => Ψ x.val * G x) = ∫ v, GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ =>
    (∫ u, Ψ (cL m₁.val u v m₂.val) ∂muM μ i l) * G (bl m₁ m₂ * lo v) * (((md (dt m₁).val)⁻¹ ^ l : ℝ) : ℂ)) ∂muM μ l i) ∧
  (IGc μ (fun y => Ψ y.val * G y⁻¹) → GeneralLinearIntegral μ (fun y => Ψ y.val * G y⁻¹) = ∫ v, GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ =>
    (∫ u, Ψ (cR m₁.val u v m₂.val) ∂muM μ i l) * G (bl m₁⁻¹ m₂⁻¹ * lo v) * (((md (dt m₂).val)⁻¹ ^ i : ℝ) : ℂ)) ∂muM μ l i)
