import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def rr (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (x : Fin n → EE k) : ℂ := ∏ i, Φ i (fun j => A.E (x j) i)

theorem surj (A : UniformInfinitePlaces k 𝕜 ι) (y : ι → GL (Fin n) 𝕜) : ∃ x, ∀ i, A.gI i x = y i := by
  set σ := (Fintype.equivFin ι).symm
  refine ⟨GeneralLinearForms.Proofs₂.AdelicIteratedConvolution.EnumeratedPlaceProduct A σ (fun a => y (σ a)), fun i => ?_⟩
  have := GeneralLinearForms.Proofs₂.AdelicIteratedConvolution.placeProjection_enumeratedPlaceProduct A σ (fun a => y (σ a)) (σ.symm i)
  rwa [Equiv.apply_symm_apply] at this

def ArchimedeanComponentMap (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : (Fin n → EE k) →L[ℝ] (Fin n → 𝕜) :=
  AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun x j => A.E (x j) i) (fun x y => by ext j; simp))
    (continuous_pi fun j => (continuous_apply i).comp (A.cont.comp (continuous_apply j)))

theorem contDiff_rr (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (h : ∀ i, ContDiff ℝ ∞ (Φ i)) : ContDiff ℝ ∞ (rr A Φ) := by
  unfold rr
  exact contDiff_prod fun i _ => (h i).comp (ArchimedeanComponentMap A i).contDiff

theorem hasCompactSupport_rr (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (h : ∀ i, HasCompactSupport (Φ i)) : HasCompactSupport (rr A Φ) := by
  have hK : IsCompact ((fun (y : ι → Fin n → 𝕜) (j : Fin n) => A.E.symm (fun i => y i j)) '' Set.univ.pi fun i => tsupport (Φ i)) :=
    (isCompact_univ_pi fun i => h i).image
      (continuous_pi fun j => A.conti.comp (continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)))
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h0
  refine hx ⟨fun i j => A.E (x j) i, fun i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i)), ?_⟩
  funext j
  exact A.E.symm_apply_apply (x j)

theorem ne_iota (A : UniformInfinitePlaces k 𝕜 ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : A.E 1 = A.E 0 := Subsingleton.elim _ _
  exact one_ne_zero (A.E.injective this)

theorem rr_zero_of_apply_zero (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (h : ∀ i, Φ i 0 = 0) : rr A Φ 0 = 0 := by
  obtain ⟨i⟩ := ne_iota A
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [← h i]
  congr 1
  funext j
  simp

theorem rr_lrow_eq_prod (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (x : GL (Fin n) (EE k)) : rr A Φ (RankinSelbergDefinitions.lastRow₄ x) = ∏ i, Φ i (ArchimedeanWhittaker.lastRow₃ (A.gI i x)) := by
  unfold rr
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  funext b
  unfold RankinSelbergDefinitions.lastRow₄ RankinSelbergDefinitions.lastEntry ArchimedeanWhittaker.lastRow₃
  rw [Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · simp

section
variable [MeasurableSpace 𝕜]
theorem zeP_eq (hm : St_mat) (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (W W' : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℂ) (s : ℂ) :
    zetaWithLastRowTest μ ν le_rfl W W' Φ s = ArchimedeanWhittaker.UnipotentQuotientIntegral₄ μ ν fun x => W x * W' x * Φ (ArchimedeanWhittaker.lastRow₃ x) * ArchimedeanWhittaker.mp x.val.det (s - ((0 : ℝ) : ℂ)) := by
  unfold zetaWithLastRowTest
  congr 1
  funext x
  unfold ArchimedeanWhittaker.archZetaIntegrand
  rw [(hm _ n).reductionTheoryField1.1, sub_self, zero_div, Complex.ofReal_zero]
  ring

theorem IN_zero (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (F : GL (Fin n) 𝕜 → ℂ) (h : ∀ x, F x = 0) : ArchimedeanWhittaker.UnipotentQuotientIntegral₄ μ ν F = 0 := by
  unfold ArchimedeanWhittaker.UnipotentQuotientIntegral₄ ArchimedeanWhittaker.inI
  simp [h]
end

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
