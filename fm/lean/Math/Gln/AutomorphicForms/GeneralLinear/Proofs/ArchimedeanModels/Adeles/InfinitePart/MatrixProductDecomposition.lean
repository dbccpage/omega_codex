import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixProductDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem archAddChar_eq_prod (hp : AdelicAnalysis.St_psi) (A : UniformInfinitePlaces k 𝕜 ι) (x : EE k) : ee x = ∏ i, ek (A.E x i) := by
  have h1 : IsIntegralAdele₂ (infiniteInclusion x) := fun v => by
    have : pv v (infiniteInclusion x) = 0 := rfl
    rw [this, norm_zero]; exact zero_le_one
  have h2 : pinf (infiniteInclusion x) = x := (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x
  rw [← A.psi, (hp k).2.2.2.2 _ h1, h2]

theorem conj_addChar (t : 𝕜) : conj (ek t) = ek (-t) := by
  simp only [ek]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat, map_neg, Complex.ofReal_neg]
  ring

def MatrixPlacesAddEquiv (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) : (Fin (n * n) → EE k) ≃+ (ι → GodementJacquet.Mx n 𝕜) where
  toFun x := fun i a c => A.E (x (finProdFinEquiv (a, c))) i
  invFun X := fun j => A.E.symm fun i => X i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv x := by
    funext j
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    exact A.E.symm_apply_apply _
  right_inv X := by
    funext i a c
    simp
  map_add' x y := by
    funext i a c
    simp

theorem continuous_matrixProductMap (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) : Continuous (MatrixPlacesAddEquiv A n) :=
  continuous_pi fun i => continuous_pi fun a => continuous_pi fun c =>
    (continuous_apply i).comp (A.cont.comp (continuous_apply _))

theorem continuous_Ph_symm₂ (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) : Continuous (MatrixPlacesAddEquiv A n).symm :=
  continuous_pi fun j => A.conti.comp (continuous_pi fun i =>
    (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply i)))

theorem pair (A : UniformInfinitePlaces k 𝕜 ι) (x u : Fin (n * n) → EE k) (i : ι) :
    -(A.E (x ⬝ᵥ u) i) = (of (MatrixPlacesAddEquiv A n x i) * of (fun a c => -(MatrixPlacesAddEquiv A n u i c a))).trace := by
  simp only [dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [MatrixPlacesAddEquiv]

theorem integrand (hp : AdelicAnalysis.St_psi) (A : UniformInfinitePlaces k 𝕜 ι) (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (x u : Fin (n * n) → EE k) :
    conj (ee (x ⬝ᵥ u)) * bT A Ψ x =
      ∏ i, Ψ i (MatrixPlacesAddEquiv A n x i) * ek (of (MatrixPlacesAddEquiv A n x i) * of (fun a c => -(MatrixPlacesAddEquiv A n u i c a))).trace := by
  rw [archAddChar_eq_prod hp A, map_prod, bT, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [conj_addChar, pair, mul_comm]
  rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem isAddHaarMeasure_matrixMeasure₂ (μ : Measure 𝕜) (n : ℕ) (hμ : μ.IsAddHaarMeasure) : (GodementJacquet.muM μ n n).IsAddHaarMeasure := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  unfold GodementJacquet.muM
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  infer_instance

theorem meas (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (hμ : μ.IsAddHaarMeasure) : ∃ c₁ : NNReal, 0 < c₁ ∧
    Measure.map (MatrixPlacesAddEquiv A n) (volume : Measure (Fin (n * n) → EE k)) = c₁ • Measure.pi fun _ : ι => GodementJacquet.muM μ n n := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have h0 : (GodementJacquet.muM μ n n).IsAddHaarMeasure := isAddHaarMeasure_matrixMeasure₂ μ n hμ
  have h1 : SigmaFinite (GodementJacquet.muM μ n n) := inferInstance
  have h2 : (Measure.pi fun _ : ι => GodementJacquet.muM μ n n).IsAddHaarMeasure := inferInstance
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin (n * n) → EE k) := Pi.borelSpace
  have i1 : (volume : Measure (EE k)).IsAddHaarMeasure := inferInstance
  have i2 : MeasurableAdd (EE k) := inferInstance
  have i3 : SigmaFinite (volume : Measure (EE k)) := inferInstance
  have i4 : (volume : Measure (Fin (n * n) → EE k)).IsAddHaarMeasure := inferInstance
  have : (Measure.map (MatrixPlacesAddEquiv A n) (volume : Measure (Fin (n * n) → EE k))).IsAddHaarMeasure :=
    (MatrixPlacesAddEquiv A n).isAddHaarMeasure_map _ (continuous_matrixProductMap A n) (continuous_Ph_symm₂ A n)
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem main : AdelicAnalysis.St_psi → ArchimedeanProductFourierTransform := by
  intro hp k _ _ 𝕜 _ _ _ μ ι _ A n hμ
  obtain ⟨c, hc, hm⟩ := meas μ A n hμ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have h0 : (GodementJacquet.muM μ n n).IsAddHaarMeasure := isAddHaarMeasure_matrixMeasure₂ μ n hμ
  have h2 : SigmaFinite (GodementJacquet.muM μ n n) := inferInstance
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin (n * n) → EE k) := Pi.borelSpace
  refine ⟨c, hc, fun Ψ u => ?_⟩
  have he : MeasurableEmbedding (MatrixPlacesAddEquiv A n) :=
    (Homeomorph.mk (MatrixPlacesAddEquiv A n).toEquiv (continuous_matrixProductMap A n) (continuous_Ph_symm₂ A n)).measurableEmbedding
  have h1 := he.integral_map (μ := (volume : Measure (Fin (n * n) → EE k)))
    (fun X : ι → GodementJacquet.Mx n 𝕜 => ∏ i, Ψ i (X i) * ek (of (X i) * of (fun a c => -(MatrixPlacesAddEquiv A n u i c a))).trace)
  rw [tE]
  simp only [integrand hp A Ψ]
  rw [← h1, hm, integral_smul_nnreal_measure,
    integral_fintype_prod_eq_prod (fun i (X : GodementJacquet.Mx n 𝕜) => Ψ i X * ek (of X * of (fun a c => -(MatrixPlacesAddEquiv A n u i c a))).trace)]
  rfl

end GeneralLinearForms.Proofs₂.MatrixProductDecomposition
