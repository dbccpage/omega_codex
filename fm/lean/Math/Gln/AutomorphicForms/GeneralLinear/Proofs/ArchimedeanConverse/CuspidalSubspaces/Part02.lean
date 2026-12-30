import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteMean
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelsOnClasses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalSubspacesPart02
open GeneralLinearForms GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem equivariant_placeConvolution (hcm : ArchimedeanModels.FiniteAndInfiniteElementsCommute) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (X : Subgroup (G k m)) (c : G k m → ℂ) (hX : ∀ x ∈ X, glInfiniteComponent x = 1)
    (i : k →+* ℂ) (F : GL (Fin m) ℝ → ℂ) (w : G k m → ℂ) (hw : Ety X c w) : Ety X c (ArchimedeanModels.cJ volume A i F w) := by
  intro x hx g
  have e : ∀ y, w (g * x * jA A i y) = c x * w (g * jA A i y) := fun y => by
    have := hcm k m x (A.infinitePlaceEmbedding₃ i y) (hX x hx)
    rw [mul_assoc, show (jA A i y : G k m) = jE (A.infinitePlaceEmbedding₃ i y) from rfl, this, ← mul_assoc, hw x hx]
  unfold ArchimedeanModels.cJ
  simp only [e]
  have e2 : (fun y => F y * (c x * w (g * jA A i y))) = fun y => c x * (F y * w (g * jA A i y)) := by
    funext y; ring
  rw [e2]
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1; funext y
  unfold ex0
  split_ifs <;> simp [mul_div_assoc]

theorem equivariant_archKernelOperatorProd (hcm : ArchimedeanModels.FiniteAndInfiniteElementsCommute) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (X : Subgroup (G k m)) (c : G k m → ℂ) (hX : ∀ x ∈ X, glInfiniteComponent x = 1)
    (β : (k →+* ℂ) → Mx m ℝ → ℝ) (w : G k m → ℂ) (hw : Ety X c w) : Ety X c (ArchimedeanModels.archKernelOperatorProd volume A β w) := by
  unfold ArchimedeanModels.archKernelOperatorProd
  induction (Finset.univ : Finset (k →+* ℂ)).toList with
  | nil => exact hw
  | cons i l ih => exact equivariant_placeConvolution hcm A X c hX i _ _ ih

theorem main : ConverseTheoremPreliminaries.St_base → ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanModels.FiniteAndInfiniteElementsCommute → ArchimedeanModels.BumpProductPreservesClass → ArchimedeanModels.BumpProductPointwiseApproximation → FiniteMeanBandIntegralNonzero → PureFormNonzeroIntegral := by
  intro _ hA hcm hclS hap habm k _ _ _ _ m h0 D X χ M₀ φ hφ a b hC hDc hDq hLI hE hP hbd
  obtain ⟨φ', hCl, hLev, hEt, hb'⟩ := habm k m h0 D X χ M₀ φ hφ a b hC hDc hDq hLI hE hP hbd
  obtain ⟨A, -⟩ := hA k
  obtain ⟨β, hβ, hβ2⟩ := hap k ℝ volume (k →+* ℂ) A ⟨m, h0, φ, hφ⟩ inferInstance
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨C, hCb⟩ := hcf.bdd
  obtain ⟨hb1, hb2⟩ := hβ2 φ' hcf.cont C hCb
  have hv : ∀ j, ∃ v' : AdelicBoundedContinuous k m, (v' : G k m → ℂ) = ArchimedeanModels.archKernelOperatorProd volume A (β j) φ' ∧ (v' = 0 ∨ InCuspidalClass ⟨m, h0, φ, hφ⟩ v') ∧ Lev Set.univ M₀ v' ∧
      Continuous fun x : GL (Fin m) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v' := fun j =>
    hclS k ℝ volume (k →+* ℂ) A ⟨m, h0, φ, hφ⟩ M₀ (β j) inferInstance (hβ j) φ' hCl hLev
  have T : Tendsto (fun j => bd (fun h => D h * ArchimedeanModels.archKernelOperatorProd volume A (β j) φ' h) a b) atTop (𝓝 (bd (fun h => D h * φ' h) a b)) := by
    unfold bd
    refine tendsto_integral_of_dominated_convergence (fun h => ‖D h‖ * C) (fun j => ?_) ((hLI a b).norm.mul_const C) (fun j => ?_) ?_
    · obtain ⟨v', e, -⟩ := hv j
      rw [← e]
      exact (hLI a b).aestronglyMeasurable.mul v'.continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun h => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb1 j h) (norm_nonneg _)
    · exact Eventually.of_forall fun h => (hb2 h).const_mul (D h)
  obtain ⟨j, hj⟩ := (T.eventually_ne hb').exists
  obtain ⟨v', e, h2, h3, h4⟩ := hv j
  refine ⟨M₀, v', ⟨h2, h3, h4, ?_⟩, ?_⟩
  · rw [e]; exact equivariant_archKernelOperatorProd hcm A X _ (fun x hx => (hC.fin x hx).1) _ _ hEt
  · rw [e]; exact hj

end GeneralLinearForms.Proofs₂.CuspidalSubspacesPart02
