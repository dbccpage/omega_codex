import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ProductIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.LevelCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.OneStep

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions
open GeneralLinearForms.Proofs₂.ProductIntegral GeneralLinearForms.Proofs₂.LevelMatrixCoefficient

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem md_det_neg (X : Matrix (Fin n) (Fin n) 𝕜) : md (-X).det = md X.det := by
  rw [Matrix.det_neg]; unfold md; simp

theorem zetaIntegral_comp_neg [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) :
    ArchimedeanZetaIntegral₃ μ (fun i X => Ψ i (-X)) m s = ArchimedeanZetaIntegral₃ μ Ψ (fun x => m (-x)) s := by
  unfold ArchimedeanZetaIntegral₃
  have : (Measure.pi fun _ : ι => GodementJacquet.muM μ n n).IsNegInvariant := by
    unfold GodementJacquet.muM
    have a1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
    have b1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
    have a2 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
    have b2 : SigmaFinite (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) := inferInstance
    have c0 : μ.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
    have c1 : (Measure.pi fun _ : Fin n => μ).IsNegInvariant := Measure.pi.isNegInvariant _
    have c2 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsNegInvariant := Measure.pi.isNegInvariant _
    exact Measure.pi.isNegInvariant _
  rw [← integral_neg_eq_self (fun X => ZIi Ψ (fun x => m (-x)) s X)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ZIi]
  have e1 : ∀ i, of ((-X) i) = -of (X i) := fun i => rfl
  have e2 : ∀ i, mp (of ((-X) i)).det (s - ((n : ℂ) + 1) / 2) = mp (of (X i)).det (s - ((n : ℂ) + 1) / 2) := fun i => by
    unfold mp; rw [e1, md_det_neg]
  rw [Finset.prod_congr rfl fun i _ => e2 i]
  congr 1
  have e3 : ∏ i, Ψ i ((-X) i) = ∏ i, Ψ i (-X i) := rfl
  rw [e3]; congr 1
  by_cases h : ∀ i, IsUnit (of (X i))
  · have h' : ∀ i, IsUnit (of ((-X) i)) := fun i => by rw [e1]; exact (h i).neg
    rw [dif_pos h, dif_pos h']
    congr 1; funext i
    apply Units.ext
    show of (X i) = -of ((-X) i)
    rw [e1, neg_neg]
  · have h' : ¬ ∀ i, IsUnit (of ((-X) i)) := fun h2 => h fun i => by
      have := (h2 i).neg; rwa [e1, neg_neg] at this
    rw [dif_neg h, dif_neg h']

def zm (k : Type) [Field k] [NumberField k] : (Ad k)ˣ :=
  ⟨1 + infiniteInclusion (-2), 1 + infiniteInclusion (-2),
    by rw [add_mul, mul_add, mul_add, ← map_mul]; simp only [one_mul, mul_one]; rw [add_assoc, ← add_assoc (infiniteInclusion (-2 : EE k)), ← map_add, ← map_add]; norm_num,
    by rw [add_mul, mul_add, mul_add, ← map_mul]; simp only [one_mul, mul_one]; rw [add_assoc, ← add_assoc (infiniteInclusion (-2 : EE k)), ← map_add, ← map_add]; norm_num⟩

theorem jE_neg_one_eq_dia : (jE (-1 : GL (Fin n) (EE k)) : G k n) = blockScalarDiagonal n (zm k) := by
  apply Units.ext
  show (1 + ((-1 : Matrix (Fin n) (Fin n) (EE k)) - 1).map infiniteInclusion : Matrix (Fin n) (Fin n) (Ad k)) = diagonal fun a => if a.val < n then ((zm k : (Ad k)ˣ) : Ad k) else 1
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, diagonal_apply_eq, a.isLt, if_true]
    show 1 + infiniteInclusion (-1 - 1 : EE k) = 1 + infiniteInclusion (-2)
    norm_num
  · simp [Matrix.one_apply_ne hab, diagonal_apply_ne _ hab]

theorem productEmbedding_neg (hpj : ElementAtInfinityEqProductOfParts) (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : pj A (-x) = blockScalarDiagonal n (zm k) * pj A x := by
  have h1 : pj A (fun _ => (-1 : GL (Fin n) 𝕜)) = blockScalarDiagonal n (zm k) := by
    rw [← jE_neg_one_eq_dia, hpj k 𝕜 ι A n (-1)]
    congr 1; funext i
    apply Units.ext
    ext a b
    show -(1 : Matrix (Fin n) (Fin n) 𝕜) a b = A.E ((-(1 : Matrix (Fin n) (Fin n) (EE k))) a b) i
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have h2 : -x = (fun _ => (-1 : GL (Fin n) 𝕜)) * x := by funext i; simp
  rw [h2, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, map_mul, ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, h1]

end GeneralLinearForms.Proofs₂.PoissonRightSide
