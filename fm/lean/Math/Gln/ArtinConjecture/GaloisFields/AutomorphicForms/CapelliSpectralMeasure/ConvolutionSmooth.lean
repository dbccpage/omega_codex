import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.IntegrationByParts
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma hasDeriv_int (Z : Fix k r) (κ φ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ) (a : LieAlgebraBasisIndex k r)
    (hφ : Continuous φ) (hdφ : Continuous (der [a] φ))
    (hφd : ∀ y, DifferentiableAt ℝ (fun s : ℝ => φ (y * ArchimedeanOneParameterSubgroup a s)) 0) (m : RamanujanSelberg.G k r → RamanujanSelberg.G k r) (hm : Continuous m) :
    HasDerivAt (fun t : ℝ => ∫ y, κ y * φ (m y * ArchimedeanOneParameterSubgroup a t) ∂Z.μ) (∫ y, κ y * der [a] φ (m y) ∂Z.μ) 0 := by
  haveI := Z.h
  haveI : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hE := continuous_Eo a
  have hK : IsCompact (tsupport κ) := hκs
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn
    (f := fun p : RamanujanSelberg.G k r × ℝ => κ p.1 * der [a] φ (m p.1 * ArchimedeanOneParameterSubgroup a p.2))
    ((hκ.comp continuous_fst).mul (hdφ.comp ((hm.comp continuous_fst).mul (hE.comp continuous_snd)))).continuousOn
  haveI : IsFiniteMeasure (Z.μ.restrict (tsupport κ)) := ⟨by simpa using hK.measure_lt_top⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1)
    (ball_mem_nhds 0 zero_lt_one)
    (F := fun t y => κ y * φ (m y * ArchimedeanOneParameterSubgroup a t)) (F' := fun t y => κ y * der [a] φ (m y * ArchimedeanOneParameterSubgroup a t))
    (bound := Set.indicator (tsupport κ) (fun _ => C))
    (Eventually.of_forall fun t => (hκ.mul (hφ.comp (hm.mul continuous_const))).aestronglyMeasurable)
    ((hκ.mul (hφ.comp (hm.mul continuous_const))).integrable_of_hasCompactSupport hκs.mul_right)
    ((hκ.mul (hdφ.comp (hm.mul continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun y t ht => by
      by_cases hh : y ∈ tsupport κ
      · rw [Set.indicator_of_mem hh]; exact hC (y, t) ⟨hh, ball_subset_closedBall ht⟩
      · rw [Set.indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport hh, zero_mul, norm_zero])
    ((integrable_indicator_iff (isClosed_tsupport κ).measurableSet).2 (integrable_const C))
    (ae_of_all _ fun y t _ => (hasDerivAt_archimedeanOneParameterSubgroup a φ hφd (m y) t).const_mul (κ y))
  simpa [Eo_zero_eq_one] using key.2

lemma conv_cont (Z : Fix k r) (κ φ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ) (hφ : Continuous φ) :
    Continuous (conv Z κ φ) := by
  haveI := Z.h
  haveI : FirstCountableTopology (RamanujanSelberg.G k r) := by set_option synthInstance.maxHeartbeats 400000 in infer_instance
  have e : conv Z κ φ = fun h => ∫ y in tsupport κ, κ y * φ (y⁻¹ * h) ∂Z.μ := by
    funext h
    unfold conv
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [e]
  exact continuous_parametric_integral_of_continuous
    ((hκ.comp continuous_snd).mul (hφ.comp (continuous_snd.inv.mul continuous_fst))) hκs

lemma lie_conv (Z : Fix k r) (κ φ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ) (a : LieAlgebraBasisIndex k r)
    (hφ : Continuous φ) (hdφ : Continuous (der [a] φ))
    (hφd : ∀ y, DifferentiableAt ℝ (fun s : ℝ => φ (y * ArchimedeanOneParameterSubgroup a s)) 0) (h : RamanujanSelberg.G k r) :
    DifferentiableAt ℝ (fun t : ℝ => conv Z κ φ (h * ArchimedeanOneParameterSubgroup a t)) 0 ∧ der [a] (conv Z κ φ) h = conv Z κ (der [a] φ) h := by
  have e : (fun t : ℝ => conv Z κ φ (h * ArchimedeanOneParameterSubgroup a t)) = fun t : ℝ => ∫ y, κ y * φ (y⁻¹ * h * ArchimedeanOneParameterSubgroup a t) ∂Z.μ := by
    funext t; unfold conv; simp only [mul_assoc]
  have hd := hasDeriv_int Z κ φ hκ hκs a hφ hdφ hφd (fun y => y⁻¹ * h) (continuous_inv.mul continuous_const)
  rw [← e] at hd
  exact ⟨hd.differentiableAt, hd.deriv⟩

lemma smo_conv_of_hasCompactSupport (Z : Fix k r) (κ φ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ) (hφ : IsSmoothAtInfinity₃ φ) :
    IsSmoothAtInfinity₃ (conv Z κ φ) := by
  have hder : ∀ l : List (LieAlgebraBasisIndex k r), der l (conv Z κ φ) = conv Z κ (der l φ) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      funext h
      show der [a] (der l (conv Z κ φ)) h = conv Z κ (der (a :: l) φ) h
      rw [ih]
      exact (lie_conv Z κ (der l φ) hκ hκs a (hφ l).1 (hφ (a :: l)).1 (fun y => (hφ l).2 a y) h).2
  intro l
  rw [hder l]
  refine ⟨conv_cont Z κ _ hκ hκs (hφ l).1, fun a h => ?_⟩
  exact (lie_conv Z κ (der l φ) hκ hκs a (hφ l).1 (hφ (a :: l)).1 (fun y => (hφ l).2 a y) h).1

end ArtinGaloisProofs.CapelliSmoothing
