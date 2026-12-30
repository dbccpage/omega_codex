import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.FiniteDifferences
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelFiniteDifferences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.GammaFactorGrowth (extendZero_apply_val)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

def P (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) : Matrix (Fin n) (Fin n) (EE k) →ₗ[ℝ] (ι → Mx n 𝕜) where
  toFun Z i a b := A.E (Z a b) i
  map_add' Z W := by funext i a b; simp
  map_smul' c Z := by
    funext i a b
    have := map_real_smul A.E.toAddMonoidHom A.cont c (Z a b)
    exact congrFun this i

theorem P_ker (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) : LinearMap.ker (P A n) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro Z W h
  refine Matrix.ext fun a b => ?_
  refine A.E.injective (funext fun i => ?_)
  exact congrFun (congrFun (congrFun h i) a) b

theorem main : KernelProductFiniteDifferenceBound := by
  intro k _ _ 𝕜 _ ι _ A n N₀ ρ F hF
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) (EE k)) := inferInstance
  have : CompleteSpace (Matrix (Fin n) (Fin n) (EE k)) := FiniteDimensional.complete ℝ _
  have : ProperSpace (Matrix (Fin n) (Fin n) (EE k)) := FiniteDimensional.proper_real _
  have hP : ContDiff ℝ (N₀ : ℕ∞ω) (P A n) := (LinearMap.toContinuousLinearMap (P A n)).contDiff
  have hf : ContDiff ℝ (N₀ : ℕ∞ω) fun Z : Matrix (Fin n) (Fin n) (EE k) => ∏ i, ex0 (F i) (P A n Z i) :=
    contDiff_prod fun i _ => (hF i).2.1.comp (contDiff_pi.1 hP i)
  have hK : IsCompact (P A n ⁻¹' (Set.pi Set.univ fun i => tsupport (ex0 (F i)))) :=
    (LinearMap.isClosedEmbedding_of_injective (P_ker A n)).isCompact_preimage (isCompact_univ_pi fun i => (hF i).1.2.1)
  have hc : HasCompactSupport fun Z : Matrix (Fin n) (Fin n) (EE k) => ∏ i, ex0 (F i) (P A n Z i) := by
    refine HasCompactSupport.intro hK fun Z hZ => ?_
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at hZ
    obtain ⟨i, hi⟩ := hZ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
  obtain ⟨C, δ, d0, h⟩ := dif_pure N₀ hf hc
  refine ⟨C, δ, d0, fun x z hx => ?_⟩
  have := h x z.val hx
  convert this using 5 with j _ i
  exact (extendZero_apply_val (F i) _).symm

end GeneralLinearForms.Proofs₂.KernelFiniteDifferences
