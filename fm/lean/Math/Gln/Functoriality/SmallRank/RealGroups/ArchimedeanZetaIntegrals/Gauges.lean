import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.MellinIntegrals
import Gln.Functoriality.SmallRank.Statements.CMFields.ConverseTheorem
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.GammaFactorStatement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem dIm {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {b : LocalHarmonicAnalysis.Lr.G 𝕜 n} (hb : b.val.BlockTriangular id) (g : LocalHarmonicAnalysis.Lr.G 𝕜 n) (a) :
    LocalHarmonicAnalysis.Lr.dI (b * g) a = ‖b.val a a‖ * LocalHarmonicAnalysis.Lr.dI g a := by
  obtain ⟨c, k, hk, hc, rfl, -⟩ := LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI g
  rw [← mul_assoc, LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact (hb.mul hc) hk, LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact hc hk, Units.val_mul, LocalHarmonicAnalysis.Lr.L.tri_diag hb hc, norm_mul]

def IsTriangularNormOneDiagonal (d : ArchimedeanGL₃ K m) : Prop := (∀ w, (d.1 w).val.BlockTriangular id ∧ ∀ a, ‖(d.1 w).val a a‖ = 1) ∧
  ∀ w, (d.2 w).val.BlockTriangular id ∧ ∀ a, ‖(d.2 w).val a a‖ = 1

theorem dI1 {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (g : ArchimedeanGL₃ K m) (w) (a) : LocalHarmonicAnalysis.Lr.dI ((d * g).1 w) a = LocalHarmonicAnalysis.Lr.dI (g.1 w) a := by
  have : (d * g).1 w = d.1 w * g.1 w := rfl
  rw [this, dIm (h.1 w).1, (h.1 w).2, one_mul]
theorem dI2 {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (g : ArchimedeanGL₃ K m) (w) (a) : LocalHarmonicAnalysis.Lr.dI ((d * g).2 w) a = LocalHarmonicAnalysis.Lr.dI (g.2 w) a := by
  have : (d * g).2 w = d.2 w * g.2 w := rfl
  rw [this, dIm (h.2 w).1, (h.2 w).2, one_mul]

theorem rootGauge_triangularNormOne_mul {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (g : ArchimedeanGL₃ K m) : simpleRootProduct (d * g) = simpleRootProduct g := by
  simp only [simpleRootProduct, dI1 h, dI2 h]
theorem realGauge_triangularNormOne_mul {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (g : ArchimedeanGL₃ K m) (ν) (w) : LocalHarmonicAnalysis.Lr.ph ν ((d * g).1 w) = LocalHarmonicAnalysis.Lr.ph ν (g.1 w) := by
  simp only [LocalHarmonicAnalysis.Lr.ph, dI1 h]
theorem complexGauge_triangularNormOne_mul {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (g : ArchimedeanGL₃ K m) (ν) (w) : LocalHarmonicAnalysis.Lr.ph ν ((d * g).2 w) = LocalHarmonicAnalysis.Lr.ph ν (g.2 w) := by
  simp only [LocalHarmonicAnalysis.Lr.ph, dI2 h]
theorem gauge_triangularNormOne_mul {d : ArchimedeanGL₃ K m} (h : IsTriangularNormOneDiagonal d) (c : Par K m) (g : ArchimedeanGL₃ K m) : phI c (d * g) = phI c g := by
  simp only [phI, realGauge_triangularNormOne_mul h, complexGauge_triangularNormOne_mul h]

theorem isTriangularNormOneDiagonal_of_unipotent {u : ArchimedeanGL₃ K m} (h : IsArchimedeanUnitriangular u) : IsTriangularNormOneDiagonal u := by
  refine ⟨fun w => ⟨fun i j hij => ?_, fun a => ?_⟩, fun w => ⟨fun i j hij => ?_, fun a => ?_⟩⟩
  · rw [h.1 w i j hij.le]; exact Matrix.one_apply_ne hij.ne'
  · rw [h.1 w a a le_rfl]; simp
  · rw [h.2 w i j hij.le]; exact Matrix.one_apply_ne hij.ne'
  · rw [h.2 w a a le_rfl]; simp

theorem one_le_finset_prod_real₂ {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ => h i

theorem one_le_rootGauge (g : ArchimedeanGL₃ K m) : 1 ≤ simpleRootProduct g := by
  refine one_le_finset_prod_real₂ _ _ fun i => one_le_finset_prod_real₂ _ _ fun j => ?_
  split_ifs
  · refine one_le_mul_of_one_le_of_one_le (one_le_finset_prod_real₂ _ _ fun w => ?_) (one_le_finset_prod_real₂ _ _ fun w => ?_)
    · have := div_pos (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.1 w) i) (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.1 w) j); linarith
    · have := div_pos (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.2 w) i) (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.2 w) j); linarith
  · exact le_rfl
theorem rootGauge_pos (g : ArchimedeanGL₃ K m) : 0 < simpleRootProduct g := lt_of_lt_of_le one_pos (one_le_rootGauge g)

theorem continuous_dI_fst (w) (a) : Continuous fun g : ArchimedeanGL₃ K m => LocalHarmonicAnalysis.Lr.dI (g.1 w) a :=
  (LocalHarmonicAnalysis.Lr.B.sm_fun_dI a).cont.comp ((continuous_apply w).comp continuous_fst)
theorem continuous_dI_snd (w) (a) : Continuous fun g : ArchimedeanGL₃ K m => LocalHarmonicAnalysis.Lr.dI (g.2 w) a :=
  (LocalHarmonicAnalysis.Lr.B.sm_fun_dI a).cont.comp ((continuous_apply w).comp continuous_snd)

theorem continuous_rootGauge : Continuous (simpleRootProduct : ArchimedeanGL₃ K m → ℝ) := by
  unfold simpleRootProduct
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)
    · exact continuous_const.add ((continuous_dI_fst w i).div (continuous_dI_fst w j) fun g => (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos _ _).ne')
    · exact continuous_const.add ((continuous_dI_snd w i).div (continuous_dI_snd w j) fun g => (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos _ _).ne')
  · exact continuous_const

theorem continuous_archimedeanGauge₂ (c : Par K m) : Continuous (phI c : ArchimedeanGL₃ K m → ℝ) := by
  unfold phI
  refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)
  · exact (LocalHarmonicAnalysis.Lr.B.continuous_sphericalVector _).comp ((continuous_apply w).comp continuous_fst)
  · exact (LocalHarmonicAnalysis.Lr.B.continuous_sphericalVector _).comp ((continuous_apply w).comp continuous_snd)
theorem archimedeanGauge_pos₃ (c : Par K m) (g : ArchimedeanGL₃ K m) : 0 < phI c g :=
  mul_pos (Finset.prod_pos fun w _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _) (Finset.prod_pos fun w _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _)

def MatrixCongruenceMap (n m : ℕ) (K : Type) [Field K] [NumberField K] : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m where
  toFun M := (fun w => LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix ℝ m n * M.1 w * (LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix ℝ m n)ᵀ, fun w => LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix ℂ m n * M.2 w * (LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix ℂ m n)ᵀ)
  map_add' M M' := by
    ext1 <;> funext w <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    ext1 <;> funext w <;> simp

theorem rI_emI_eq_one_add_Te (h : n ≤ m) (g : ArchimedeanGL₃ K n) : rI (archimedeanEmbedding h g) = 1 + MatrixCongruenceMap n m K (rI g - 1) := by
  ext1 <;> funext w
  · show ((archimedeanEmbedding h g).1 w).val = _
    rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; rfl
  · show ((archimedeanEmbedding h g).2 w).val = _
    rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd]; rfl

theorem ht_em (h : n ≤ m) : ∃ C : ℝ, ∀ g : ArchimedeanGL₃ K n, ht (archimedeanEmbedding h g) ≤ C * ht g := by
  obtain ⟨T, T0, hT⟩ := SemilinearMapClass.bound_of_continuous (MatrixCongruenceMap n m K) (LinearMap.continuous_of_finiteDimensional _)
  have b : ∀ g : ArchimedeanGL₃ K n, ‖rI (archimedeanEmbedding h g)‖ ≤ ‖(1 : ArchimedeanMatrixAlgebra₂ K m)‖ + T * (‖rI g‖ + ‖(1 : ArchimedeanMatrixAlgebra₂ K n)‖) := fun g => by
    rw [rI_emI_eq_one_add_Te]
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact (hT _).trans (by gcongr; exact norm_sub_le _ _)
  refine ⟨1 + 2 * ‖(1 : ArchimedeanMatrixAlgebra₂ K m)‖ + T * (1 + 2 * ‖(1 : ArchimedeanMatrixAlgebra₂ K n)‖), fun g => ?_⟩
  have b1 := b g
  have b2 := b g⁻¹
  rw [_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_inv] at b2
  have h1 := one_le_ht g
  unfold ht at *
  have p := norm_nonneg (rI g); have q := norm_nonneg (rI g⁻¹)
  have o1 := norm_nonneg (1 : ArchimedeanMatrixAlgebra₂ K m); have o2 := norm_nonneg (1 : ArchimedeanMatrixAlgebra₂ K n)
  nlinarith [mul_nonneg T0.le p, mul_nonneg T0.le q, mul_nonneg T0.le o2, mul_nonneg o1 p, mul_nonneg o1 q]
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

section loc
variable {R : Type} [CommRing R]
theorem dd {D : GL (Fin m) R} (hD : D.val = diagonal fun i : Fin m => (-1 : R) ^ i.val) : D⁻¹ = D := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, hD, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
  congr 1; funext i
  rw [← mul_pow]; simp

theorem conj_ent {D u : GL (Fin m) R} (hD : D.val = diagonal fun i : Fin m => (-1 : R) ^ i.val) (i j : Fin m) :
    (D * u * D⁻¹).val i j = (-1) ^ i.val * u.val i j * (-1) ^ j.val := by
  rw [dd hD, Units.val_mul, Units.val_mul, hD, mul_diagonal, diagonal_mul]

theorem conj_uni {D u : GL (Fin m) R} (hD : D.val = diagonal fun i : Fin m => (-1 : R) ^ i.val) (hu : UniT u) : UniT (D * u * D⁻¹) := by
  intro i j hij
  rw [conj_ent hD, hu i j hij]
  rcases hij.eq_or_lt with h | h
  · subst h; simp [← mul_pow]
  · rw [Matrix.one_apply_ne h.ne']; simp

theorem conj_sup {D u : GL (Fin m) R} (hD : D.val = diagonal fun i : Fin m => (-1 : R) ^ i.val) :
    supA (D * u * D⁻¹).val = -supA u.val := by
  unfold supA
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 h)
    rw [conj_ent hD, ← this, pow_succ, mul_comm _ (u.val i j)]
    have e : ((-1 : R) ^ i.val) * (-1) ^ i.val = 1 := by rw [← mul_pow]; simp
    linear_combination (-u.val i j) * e
  · simp
end loc

theorem isUnit_diagonal_neg_one_pow : IsUnit (diagonal fun i : Fin m => (-1 : K) ^ i.val) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp)

theorem toGL_diagonal_sign_val : (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)).val = diagonal fun i : Fin m => (-1 : K) ^ i.val :=
  Classical.epsilon_spec (p := fun g : GL (Fin m) K => g.val = diagonal fun i : Fin m => (-1 : K) ^ i.val) ⟨isUnit_diagonal_neg_one_pow.unit, isUnit_diagonal_neg_one_pow.unit_spec⟩

theorem eI1 (w) : ((eI K m).1 w).val = diagonal fun i : Fin m => (-1 : ℝ) ^ i.val := by
  have : (eI K m).1 w = GeneralLinearGroup.map (reE w) (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)) := rfl
  rw [this]
  ext i j
  rw [GeneralLinearGroup.map_apply, toGL_diagonal_sign_val]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]
theorem eI2 (w) : ((eI K m).2 w).val = diagonal fun i : Fin m => (-1 : ℂ) ^ i.val := by
  have : (eI K m).2 w = GeneralLinearGroup.map (coE w) (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)) := rfl
  rw [this]
  ext i j
  rw [GeneralLinearGroup.map_apply, toGL_diagonal_sign_val]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem isTriangularNormOneDiagonal_alternatingSign : IsTriangularNormOneDiagonal (eI K m) := by
  refine ⟨fun w => ⟨fun i j hij => ?_, fun a => ?_⟩, fun w => ⟨fun i j hij => ?_, fun a => ?_⟩⟩
  · rw [eI1]; exact Matrix.diagonal_apply_ne _ (ne_of_lt hij).symm
  · rw [eI1]; simp
  · rw [eI2]; exact Matrix.diagonal_apply_ne _ (ne_of_lt hij).symm
  · rw [eI2]; simp

theorem unipotent_conj_alternatingSign {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular (eI K m * u * (eI K m)⁻¹) :=
  ⟨fun w => conj_uni (eI1 w) (hu.1 w), fun w => conj_uni (eI2 w) (hu.2 w)⟩

theorem cb_false_conj_eI_eq_cb_true {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) : cb false (eI K m * u * (eI K m)⁻¹) = cb true u := by
  have e1 : ∀ w, supA ((eI K m * u * (eI K m)⁻¹).1 w).val = -supA (u.1 w).val := fun w => conj_sup (eI1 w)
  have e2 : ∀ w, supA ((eI K m * u * (eI K m)⁻¹).2 w).val = -supA (u.2 w).val := fun w => conj_sup (eI2 w)
  simp only [cb, LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter, e1, e2, Bool.false_eq_true, if_false, if_true, Complex.neg_re, mul_neg, Finset.sum_neg_distrib, ← neg_add,
    Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]

section sg
variable {R : Type} [CommRing R]
theorem neg_one_mat {S : Type} [CommRing S] (f : R →+* S) : (-1 : Matrix (Fin n) (Fin n) R).map f = -1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]
theorem pow_mat (m : ℕ) : (-1 : Matrix (Fin n) (Fin n) R) ^ m = ((-1 : R) ^ m) • 1 := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]
theorem map_neg_one_pow_val {S : Type} [CommRing S] (f : R →+* S) (m : ℕ) :
    (GeneralLinearGroup.map f ((-1 : GL (Fin n) R) ^ m)).val = ((-1 : S) ^ m) • 1 := by
  rw [map_pow, Units.val_pow_eq_pow_val, ← pow_mat]
  congr 1
  ext i j
  rw [GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]
end sg
theorem sg1 (w) : ((TotallyRealFunctoriality.sgI K n).1 w).val = ((-1 : ℝ) ^ n) • 1 := map_neg_one_pow_val (reE w) n
theorem sg2 (w) : ((TotallyRealFunctoriality.sgI K n).2 w).val = ((-1 : ℂ) ^ n) • 1 := map_neg_one_pow_val (coE w) n

theorem isTriangularNormOneDiagonal_sign : IsTriangularNormOneDiagonal (TotallyRealFunctoriality.sgI K n) := by
  refine ⟨fun w => ⟨fun i j hij => ?_, fun a => ?_⟩, fun w => ⟨fun i j hij => ?_, fun a => ?_⟩⟩
  · have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [sg1]; simp [Matrix.one_apply_ne hne]
  · rw [sg1]; simp
  · have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [sg2]; simp [Matrix.one_apply_ne hne]
  · rw [sg2]; simp

theorem archimedeanSign_comm (u : ArchimedeanGL₃ K n) : TotallyRealFunctoriality.sgI K n * u = u * TotallyRealFunctoriality.sgI K n := by
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · show ((TotallyRealFunctoriality.sgI K n).1 w * u.1 w).val = (u.1 w * (TotallyRealFunctoriality.sgI K n).1 w).val
    rw [Units.val_mul, Units.val_mul, sg1]; simp
  · show ((TotallyRealFunctoriality.sgI K n).2 w * u.2 w).val = (u.2 w * (TotallyRealFunctoriality.sgI K n).2 w).val
    rw [Units.val_mul, Units.val_mul, sg2]; simp
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem le_htNr {H : ArchimedeanGL₃ K m → ℝ} (H0 : ∀ g, 0 ≤ H g) (hw : ∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g) {C : ℝ} {r : ℕ}
    (h : ∀ g, H g ≤ C * ht g ^ r) (g : ArchimedeanGL₃ K m) : H g ≤ C * htN r g := by
  have := norm_le_unipotentInfHeight_of_norm_invariant (w := fun g => ((H g : ℝ) : ℂ)) (C := C) (r := r) (fun u hu g => by simp only [hw u hu g])
    (fun g => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H0 g)]; exact h g) g
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H0 g)] at this

def C2 (νs : Measure (ArchimedeanGL₃ K n)) : Prop := ∀ r : ℕ, ∃ x : ℝ, ∀ σ, x < σ → ∃ N : ℕ, ∀ H : ArchimedeanGL₃ K n → ℝ, Measurable H →
  (∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g) → (∀ g, 0 ≤ H g ∧ H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N ≤ ht g ^ r) →
  Integrable (fun h => H h * adI h ^ σ) νs

theorem rootGauge_archimedeanEmbedding_unipotent_mul {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : simpleRootProduct (archimedeanEmbedding n.le_succ (u * g)) = simpleRootProduct (archimedeanEmbedding n.le_succ g) := by
  rw [_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_mul₂, rootGauge_triangularNormOne_mul (isTriangularNormOneDiagonal_of_unipotent (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent _ hu))]

theorem dom_pair {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {U : Set ℂ} {r : ℕ}
    (FN : ∀ τ u g, IsArchimedeanUnitriangular u → ‖F τ (u * g)‖ = ‖F τ g‖) (fN : ∀ τ u g, IsArchimedeanUnitriangular u → ‖f τ (u * g)‖ = ‖f τ g‖)
    (Fb : ∀ N : ℕ, ∃ C : ℝ, ∀ τ ∈ U, ∀ g, ‖F τ g‖ * simpleRootProduct g ^ N ≤ C * ht g ^ r)
    (fb : ∃ C : ℝ, ∀ τ ∈ U, ∀ g, ‖f τ g‖ ≤ C * ht g ^ r) :
    ∃ x : ℝ, 0 ≤ x ∧ IsUniformlyDominatedFamily νs adI (fun τ h => F τ (archimedeanEmbedding n.le_succ h) * f τ h) U x := by
  obtain ⟨C₁, hC₁⟩ := ht_em (K := K) (n.le_succ)
  obtain ⟨x₀, hx₀⟩ := c2 (r + r)
  refine ⟨max (x₀ + 1 / 2) 0, le_max_right _ _, fun a b xa ab => ?_⟩
  have xa' : x₀ + 1 / 2 < a := lt_of_le_of_lt (le_max_left _ _) xa
  obtain ⟨Na, ha⟩ := hx₀ (a - 1 / 2) (by linarith)
  obtain ⟨Nb, hb⟩ := hx₀ (b - 1 / 2) (by linarith)
  set N := max Na Nb
  obtain ⟨C2', h2⟩ := Fb N
  obtain ⟨C3, h3⟩ := fb
  set Cc := |C2'| * |C₁| ^ r * |C3|
  set H : ArchimedeanGL₃ K n → ℝ := fun h => htN (r + r) h / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N with hH
  have rp : ∀ h : ArchimedeanGL₃ K n, 0 < simpleRootProduct (archimedeanEmbedding n.le_succ h) := fun h => rootGauge_pos _
  have Hm : Measurable H := (measurable_unipotentInfHeight _).div ((continuous_rootGauge.comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).pow N).measurable
  have HN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g := fun u hu g => by
    simp only [hH, unipotentInfHeight_unipotent_mul _ hu, rootGauge_archimedeanEmbedding_unipotent_mul hu]
  have H0 : ∀ g, 0 ≤ H g := fun g => div_nonneg (unipotentInfHeight_nonneg _ g) (pow_nonneg (rp g).le _)
  have Hb : ∀ M ≤ N, ∀ g, 0 ≤ H g ∧ H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ M ≤ ht g ^ (r + r) := fun M hM g => by
    refine ⟨H0 g, ?_⟩
    have a1 : simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ M ≤ simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N := pow_le_pow_right₀ (one_le_rootGauge _) hM
    calc H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ M ≤ H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N := by gcongr; exact H0 g
      _ = htN (r + r) g := by simp only [hH]; field_simp [(rp g).ne']
      _ ≤ _ := unipotentInfHeight_le_height_pow _ g
  have ia := ha H Hm HN (Hb Na (le_max_left _ _))
  have ib := hb H Hm HN (Hb Nb (le_max_right _ _))
  refine ⟨fun h => Cc * H h, ?_, ?_, fun τ hτ h => ?_⟩
  · simpa only [mul_assoc] using ia.const_mul Cc
  · simpa only [mul_assoc] using ib.const_mul Cc
  · set Pn : ArchimedeanGL₃ K n → ℝ := fun h => ‖F τ (archimedeanEmbedding n.le_succ h) * f τ h‖ * simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N with hPn
    have P0 : ∀ g, 0 ≤ Pn g := fun g => mul_nonneg (norm_nonneg _) (pow_nonneg (rp g).le _)
    have PN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, Pn (u * g) = Pn g := fun u hu g => by
      simp only [hPn, norm_mul, _root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_mul₂, FN τ _ _ (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent _ hu), fN τ _ _ hu]
      rw [rootGauge_triangularNormOne_mul (isTriangularNormOneDiagonal_of_unipotent (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent _ hu))]
    have Pb : ∀ g, Pn g ≤ Cc * ht g ^ (r + r) := fun g => by
      have b1 := h2 τ hτ (archimedeanEmbedding n.le_succ g)
      have b3 := h3 τ hτ g
      have b2 := hC₁ g
      have g0 := ht_pos g
      have e0 := ht_pos (archimedeanEmbedding n.le_succ g)
      have d1 : ‖F τ (archimedeanEmbedding n.le_succ g)‖ * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N ≤ |C2'| * |C₁| ^ r * ht g ^ r := b1.trans (by
        calc C2' * ht (archimedeanEmbedding n.le_succ g) ^ r ≤ |C2'| * ht (archimedeanEmbedding n.le_succ g) ^ r := by gcongr; exact le_abs_self _
          _ ≤ |C2'| * (|C₁| * ht g) ^ r := by
            gcongr
            exact b2.trans (by gcongr; exact le_abs_self _)
          _ = _ := by rw [mul_pow]; ring)
      have d2 : ‖f τ g‖ ≤ |C3| * ht g ^ r := b3.trans (by gcongr; exact le_abs_self _)
      simp only [hPn, norm_mul]
      calc ‖F τ (archimedeanEmbedding n.le_succ g)‖ * ‖f τ g‖ * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N
          = (‖F τ (archimedeanEmbedding n.le_succ g)‖ * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N) * ‖f τ g‖ := by ring
        _ ≤ (|C2'| * |C₁| ^ r * ht g ^ r) * (|C3| * ht g ^ r) := by gcongr
        _ = _ := by simp only [Cc]; ring
    have := le_htNr P0 PN Pb h
    have q := rp h
    simp only [hH]
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos q N)]
    exact this

def dl (c : Par K m) : Par K m := (fun w i => -c.1 w i.rev, fun w i => -c.2 w i.rev)

def C3 (K : Type) [Field K] [NumberField K] : Prop := ∀ (m : ℕ) (c : Par K m) g, phI c (ArchimedeanAntidiagonal K m * tI g) = phI (dl c) g ∧ simpleRootProduct (ArchimedeanAntidiagonal K m * tI g) = simpleRootProduct g

theorem tilde_apply_eq₂ (W : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) : TotallyRealFunctoriality.dualWhittakerArchimedean W g = W (ArchimedeanAntidiagonal K m * tI g) := rfl

theorem norm_tilde_unipotent_invariant {w : ArchimedeanGL₃ K m → ℂ} (hw : ∀ u, IsArchimedeanUnitriangular u → ∀ g, ‖w (u * g)‖ = ‖w g‖) {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K m) :
    ‖TotallyRealFunctoriality.dualWhittakerArchimedean w (u * g)‖ = ‖TotallyRealFunctoriality.dualWhittakerArchimedean w g‖ := by
  rw [tilde_apply_eq₂, tilde_apply_eq₂, antidiagonal_mul_invTranspose_eq, antidiagonal_mul_invTranspose_eq, RankinSelbergTheory.LocalIntegrandEulerProduct.tI_mul₂, hw _ (RankinSelbergTheory.LocalIntegrandEulerProduct.star_archimedean_unipotent hu)]

theorem continuous_tilde {W : ArchimedeanGL₃ K m → ℂ} (h : Continuous W) : Continuous (TotallyRealFunctoriality.dualWhittakerArchimedean W) := h.comp RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution

theorem norm_tilde_sign_mul_unipotent_mul {w : ArchimedeanGL₃ K n → ℂ} (hw : ∀ u, IsArchimedeanUnitriangular u → ∀ g, ‖w (u * g)‖ = ‖w g‖) {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) :
    ‖TotallyRealFunctoriality.dualWhittakerArchimedean w (TotallyRealFunctoriality.sgI K n * (u * g))‖ = ‖TotallyRealFunctoriality.dualWhittakerArchimedean w (TotallyRealFunctoriality.sgI K n * g)‖ := by
  rw [← mul_assoc, archimedeanSign_comm, mul_assoc, norm_tilde_unipotent_invariant hw hu]

def C1 (νs : Measure (ArchimedeanGL₃ K n)) : Prop := ∀ (c : Par K (n + 1)) (c' : Par K n) (σ : ℝ), Str 0 ⊤ σ c c' → ∃ N : ℕ, Integrable
    (fun h => phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N * phI c' h * adI h ^ (σ - 1 / 2)) νs

theorem dom_sharp {νs : Measure (ArchimedeanGL₃ K n)} (c1 : C1 νs) {c : Par K (n + 1)} {c' : Par K n} {F : ArchimedeanGL₃ K (n + 1) → ℂ} {f : ArchimedeanGL₃ K n → ℂ}
    {x : ℝ} {U : Set ℂ} (hF : ∀ N : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * simpleRootProduct g ^ N ≤ C * phI c g) (hf : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * phI c' g)
    (hs : ∀ σ : ℝ, x < σ → Str 0 ⊤ (σ : ℂ) c c') : IsUniformlyDominatedFamily νs adI (fun _ h => F (archimedeanEmbedding n.le_succ h) * f h) U x := by
  intro a b xa ab
  obtain ⟨Na, ia⟩ := c1 c c' a (hs a xa)
  obtain ⟨Nb, ib⟩ := c1 c c' b (hs b (by linarith))
  set N := max Na Nb
  obtain ⟨C2', h2⟩ := hF N
  obtain ⟨C3, h3⟩ := hf
  set Cc := |C2'| * |C3|
  have Cc0 : 0 ≤ Cc := by positivity
  set D : ArchimedeanGL₃ K n → ℝ := fun h => Cc * (phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N * phI c' h) with hD
  have rp : ∀ h : ArchimedeanGL₃ K n, 0 < simpleRootProduct (archimedeanEmbedding n.le_succ h) := fun h => rootGauge_pos _
  have Dc : Continuous D := by
    exact continuous_const.mul ((((continuous_archimedeanGauge₂ c).comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).div ((continuous_rootGauge.comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).pow N) fun h => (pow_pos (rp h) N).ne').mul (continuous_archimedeanGauge₂ c'))
  have key : ∀ (σ : ℝ) (M : ℕ), M ≤ N → Integrable
      (fun h => phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ M * phI c' h * adI h ^ (σ - 1 / 2)) νs →
      Integrable (fun h => D h * adI h ^ (σ - 1 / 2)) νs := fun σ M hM hi => by
    refine (hi.const_mul Cc).mono' ?_ (Eventually.of_forall fun h => ?_)
    · exact (Dc.mul (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun h => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h).ne')).aestronglyMeasurable
    · have a0 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h
      have q0 := Real.rpow_nonneg a0.le (σ - 1 / 2)
      have p1 := archimedeanGauge_pos₃ c (archimedeanEmbedding n.le_succ h)
      have p2 := archimedeanGauge_pos₃ c' h
      have e1 : simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ M ≤ simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N := pow_le_pow_right₀ (one_le_rootGauge _) hM
      have e2 : phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N ≤ phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ M := by
        have := pow_pos (rp h) M
        gcongr
      rw [Real.norm_of_nonneg (by have := pow_pos (rp h) N; simp only [hD]; positivity), ← mul_assoc]
      simp only [hD]
      gcongr
  refine ⟨D, key a Na (le_max_left _ _) ia, key b Nb (le_max_right _ _) ib, fun τ hτ h => ?_⟩
  have b1 := h2 (archimedeanEmbedding n.le_succ h)
  have b3 := h3 h
  have q := pow_pos (rp h) N
  have p1 := archimedeanGauge_pos₃ c (archimedeanEmbedding n.le_succ h)
  have p2 := archimedeanGauge_pos₃ c' h
  have d1 : ‖F (archimedeanEmbedding n.le_succ h)‖ ≤ |C2'| * (phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N) := by
    rw [← mul_div_assoc, le_div_iff₀ q]
    exact b1.trans (by gcongr; exact le_abs_self _)
  have d2 : ‖f h‖ ≤ |C3| * phI c' h := b3.trans (by gcongr; exact le_abs_self _)
  simp only [norm_mul, hD, Cc]
  calc ‖F (archimedeanEmbedding n.le_succ h)‖ * ‖f h‖ ≤ (|C2'| * (phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N)) * (|C3| * phI c' h) := by gcongr
    _ = _ := by ring

theorem dom_mono {X : Type} [MeasurableSpace X] {ν : Measure X} {ad : X → ℝ} {P : ℂ → X → ℂ} {U : Set ℂ} {x x' : ℝ} (h : IsUniformlyDominatedFamily ν ad P U x)
    (hx : x ≤ x') : IsUniformlyDominatedFamily ν ad P U x' := fun a b xa ab => h a b (by linarith) ab

def ArchimedeanZetaIntegrand₂ (F : ArchimedeanGL₃ K (n + 1) → ℂ) (f : ArchimedeanGL₃ K n → ℂ) (h : ArchimedeanGL₃ K n) : ℂ := F (archimedeanEmbedding n.le_succ h) * f h
def DualZetaIntegrand (F : ArchimedeanGL₃ K (n + 1) → ℂ) (f : ArchimedeanGL₃ K n → ℂ) (h : ArchimedeanGL₃ K n) : ℂ := TotallyRealFunctoriality.dualWhittakerArchimedean F (archimedeanEmbedding n.le_succ h) * TotallyRealFunctoriality.dualWhittakerArchimedean f (TotallyRealFunctoriality.sgI K n * h)

theorem zetaIntegral_eq_mellinIntegral (νs : Measure (ArchimedeanGL₃ K n)) (F : ArchimedeanGL₃ K (n + 1) → ℂ) (f : ArchimedeanGL₃ K n → ℂ) (s) : PsI νs F f s = MellinIntegral₂ νs adI (ArchimedeanZetaIntegrand₂ F f) s := rfl
theorem dualZetaIntegral_eq_mellinIntegral (νs : Measure (ArchimedeanGL₃ K n)) (F : ArchimedeanGL₃ K (n + 1) → ℂ) (f : ArchimedeanGL₃ K n → ℂ) (s) : DualZetaIntegral₃ νs F f s = MellinIntegral₂ νs adI (DualZetaIntegrand F f) s := rfl

structure EntireFamilyPairBounds (U : Set ℂ) (F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ) (f : ℂ → ArchimedeanGL₃ K n → ℂ) (r : ℕ) : Prop where
  Fc : ∀ τ, Continuous (F τ)
  fc : ∀ τ, Continuous (f τ)
  DifferentiableFamily : ∀ g, Differentiable ℂ (F · g)
  fd : ∀ g, Differentiable ℂ (f · g)
  NormFamilyUnipotentMul : ∀ τ u g, IsArchimedeanUnitriangular u → ‖F τ (u * g)‖ = ‖F τ g‖
  fN : ∀ τ u g, IsArchimedeanUnitriangular u → ‖f τ (u * g)‖ = ‖f τ g‖
  Fb : ∀ N : ℕ, ∃ C : ℝ, ∀ τ ∈ U, ∀ g, ‖F τ g‖ * simpleRootProduct g ^ N ≤ C * ht g ^ r
  fb : ∃ C : ℝ, ∀ τ ∈ U, ∀ g, ‖f τ g‖ ≤ C * ht g ^ r

theorem lp_dual (c3 : C3 K) {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ} (h : EntireFamilyPairBounds U F f r) :
    EntireFamilyPairBounds U (fun τ => TotallyRealFunctoriality.dualWhittakerArchimedean (F τ)) (fun τ g => TotallyRealFunctoriality.dualWhittakerArchimedean (f τ) (TotallyRealFunctoriality.sgI K n * g)) r := by
  obtain ⟨A, hA⟩ := height_antidiagonal_mul_invTranspose_le (K := K) (m := n + 1)
  obtain ⟨B, hB⟩ := height_antidiagonal_mul_invTranspose_le (K := K) (m := n)
  refine ⟨fun τ => continuous_tilde (h.Fc τ), fun τ => (continuous_tilde (h.fc τ)).comp (continuous_const.mul continuous_id), fun g => h.DifferentiableFamily _,
    fun g => h.fd _, fun τ u g hu => norm_tilde_unipotent_invariant (fun u hu g => h.NormFamilyUnipotentMul τ u g hu) hu g, fun τ u g hu => norm_tilde_sign_mul_unipotent_mul (fun u hu g => h.fN τ u g hu) hu g,
    fun N => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h.Fb N
    refine ⟨|C| * |A| ^ r, fun τ hτ g => ?_⟩
    have := hC τ hτ (ArchimedeanAntidiagonal K (n + 1) * tI g)
    rw [(c3 _ 0 g).2] at this
    refine this.trans ?_
    calc C * ht (ArchimedeanAntidiagonal K (n + 1) * tI g) ^ r ≤ |C| * (|A| * ht g) ^ r := by
          have p := ht_pos (ArchimedeanAntidiagonal K (n + 1) * tI g)
          gcongr
          · exact le_abs_self _
          · exact (hA g).trans (by have := ht_pos g; gcongr; exact le_abs_self _)
      _ = _ := by rw [mul_pow]; ring
  · obtain ⟨C, hC⟩ := h.fb
    refine ⟨|C| * (|B| * ht (TotallyRealFunctoriality.sgI K n)) ^ r, fun τ hτ g => ?_⟩
    have := hC τ hτ (ArchimedeanAntidiagonal K n * tI (TotallyRealFunctoriality.sgI K n * g))
    refine this.trans ?_
    calc C * ht (ArchimedeanAntidiagonal K n * tI (TotallyRealFunctoriality.sgI K n * g)) ^ r ≤ |C| * (|B| * (ht (TotallyRealFunctoriality.sgI K n) * ht g)) ^ r := by
          have p := ht_pos (ArchimedeanAntidiagonal K n * tI (TotallyRealFunctoriality.sgI K n * g))
          gcongr
          · exact le_abs_self _
          · refine (hB _).trans ?_
            have := ht_pos (TotallyRealFunctoriality.sgI K n * g)
            have a1 := ht_mul (TotallyRealFunctoriality.sgI K n) g
            calc B * ht (TotallyRealFunctoriality.sgI K n * g) ≤ |B| * ht (TotallyRealFunctoriality.sgI K n * g) := by gcongr; exact le_abs_self _
              _ ≤ _ := by gcongr
      _ = _ := by rw [← mul_assoc, mul_pow (|B| * ht (TotallyRealFunctoriality.sgI K n))]; ring

theorem lp_dom {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) (c3 : C3 K) {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ}
    (h : EntireFamilyPairBounds U F f r) : ∃ x : ℝ, 0 ≤ x ∧ IsUniformlyDominatedFamily νs adI (fun τ => ArchimedeanZetaIntegrand₂ (F τ) (f τ)) U x ∧ IsUniformlyDominatedFamily νs adI (fun τ => DualZetaIntegrand (F τ) (f τ)) U x := by
  obtain ⟨x1, p1, d1⟩ := dom_pair c2 h.NormFamilyUnipotentMul h.fN h.Fb h.fb
  have h' := lp_dual c3 h
  obtain ⟨x2, p2, d2⟩ := dom_pair c2 h'.NormFamilyUnipotentMul h'.fN h'.Fb h'.fb
  exact ⟨max x1 x2, le_max_of_le_left p1, dom_mono d1 (le_max_left _ _), dom_mono d2 (le_max_right _ _)⟩

theorem measurable_zetaIntegrand₂ {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ} (h : EntireFamilyPairBounds U F f r) (τ : ℂ) :
    Measurable (ArchimedeanZetaIntegrand₂ (F τ) (f τ)) :=
  (((h.Fc τ).comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).mul (h.fc τ)).measurable
theorem measurable_dualZetaIntegrand (c3 : C3 K) {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ} (h : EntireFamilyPairBounds U F f r) (τ : ℂ) :
    Measurable (DualZetaIntegrand (F τ) (f τ)) :=
  measurable_zetaIntegrand₂ (lp_dual c3 h) τ
theorem differentiable_zetaIntegrand {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ} (h : EntireFamilyPairBounds U F f r) (g) :
    Differentiable ℂ (fun τ => ArchimedeanZetaIntegrand₂ (F τ) (f τ) g) := (h.DifferentiableFamily _).mul (h.fd _)
theorem differentiable_dualZetaIntegrand (c3 : C3 K) {U : Set ℂ} {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ} (h : EntireFamilyPairBounds U F f r) (g) :
    Differentiable ℂ (fun τ => DualZetaIntegrand (F τ) (f τ) g) := differentiable_zetaIntegrand (lp_dual c3 h) g
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)

structure FT {K : Type} [Field K] [NumberField K] {m : ℕ} (W : ℂ → ArchimedeanGL₃ K m → ℂ) : Prop where
  hol : ∀ g, Differentiable ℂ (W · g)
  cont : ∀ τ, Continuous (W τ)
  ne : ∀ τ, IsArchimedeanUnipotentEquivariant false (W τ)
  bd : ∀ R : ℝ, ∃ r : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), ∀ τ : ℂ, ‖τ‖ ≤ R → ∀ g x, ‖W τ (g * x)‖ * simpleRootProduct g ^ N ≤ C * ht g ^ r * ht x ^ B

def DivisionByLeastPower : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (W : ℂ → ArchimedeanGL₃ K m → ℂ) (g₀ : ArchimedeanGL₃ K m), FT W → W 1 g₀ ≠ 0 →
  ∃ (r : ℕ) (V : ℂ → ArchimedeanGL₃ K m → ℂ), FT V ∧ (∀ τ g, W τ g = τ ^ r * V τ g) ∧ ∃ g, V 0 g ≠ 0

def WhittakerRightTranslates : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ) (ω : Hecke K), FT V → UHe ω →
  (∀ (z : IdeleGroup₃ K) g, V 0 ((scA (ι := Fin (n + 1)) z).1 * g) = ω.χ (z.1, 1) * V 0 g) → (∃ g, V 0 g ≠ 0) →
  TotallyRealFunctoriality.WhittakerFamily (n := n) ω (range fun x : ArchimedeanGL₃ K (n + 1) => fun g => V 0 (eI K (n + 1) * g * x))

def ExistsOpenBlockParameterSet : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (k : RP K → Fin m → ℕ) (S : Set (Par K m)) (φ : Par K m → ℂ),
  Gen (BlockParameterCone₂ k) S → Differentiable ℂ φ → (∃ c, φ c ≠ 0) → ∃ V : Set (Par K m), IsOpen V ∧ V.Nonempty ∧ V ⊆ S ∧ V ⊆ BlockParameterCone₂ k ∧
    (∀ c ∈ V, φ c ≠ 0) ∧ ∀ c ∈ V, ∀ i, (∀ w, |((cn k c).1 w i).re| < 1 / 8) ∧ ∀ w, |(c.2 w i).re| < 1 / 8

def SmoothingRightTranslation : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) a (x : ArchimedeanGL₃ K m),
  ν.IsHaarMeasure → (glL (RP K) (CP K) m).Test a → ∃ a', (glL (RP K) (CP K) m).Test a' ∧ ∀ (f : ArchimedeanGL₃ K m → ℂ) g,
    Jac lN (RightConvolution₃ ν (fun y => a (rI y)) f) (g * x) = Jac lN (RightConvolution₃ ν (fun y => a' (rI y)) f) g
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem ft_comp_differentiable_parameter {lN : Measure (ArchUnipotent K m)} {ν : Measure (ArchimedeanGL₃ K m)} {e l k} {w : Par K m → ArchimedeanGL₃ K m → ℂ} (h : EntireWhittakerFamily₂ lN ν e l k w)
    {L : ℂ → Par K m} (hL : Differentiable ℂ L) : FT fun τ => w (L τ) := by
  refine ⟨fun g => (h.hol g).comp hL, fun τ => ?_, fun τ => h.ne _, fun R => ?_⟩
  · exact h.cont.comp (continuous_const.prodMk continuous_id)
  · obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hL.continuous.continuousOn
    obtain ⟨r, hr⟩ := h.bd C₀
    refine ⟨r, fun N => ?_⟩
    obtain ⟨C, B, hC⟩ := hr N
    exact ⟨C, B, fun τ hτ g x => hC _ (hC₀ τ (by simpa using hτ)) g x⟩

theorem NE_norm {b : Bool} {w : ArchimedeanGL₃ K m → ℂ} (h : IsArchimedeanUnipotentEquivariant b w) {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (g) : ‖w (u * g)‖ = ‖w g‖ := by
  rw [h u hu, norm_mul, RankinSelbergTheory.LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]

theorem eI_mul_mul_eq_conj_mul (x : ArchimedeanGL₃ K m) (u g : ArchimedeanGL₃ K m) : eI K m * (u * g) * x = (eI K m * u * (eI K m)⁻¹) * (eI K m * g * x) := by
  simp only [mul_assoc, inv_mul_cancel_left]

theorem pow_ht_mono (g : ArchimedeanGL₃ K m) {a b : ℕ} (h : a ≤ b) : ht g ^ a ≤ ht g ^ b := pow_le_pow_right₀ (one_le_ht g) h

theorem mul_mul_le_abs_mul_mul_mul {C p e g X : ℝ} (h : p ≤ e * g) (p0 : 0 ≤ p) (X0 : 0 ≤ X) : C * p * X ≤ |C| * e * X * g := by
  have a : C * p ≤ |C| * (e * g) := mul_le_mul (le_abs_self C) h p0 (abs_nonneg C)
  calc C * p * X ≤ |C| * (e * g) * X := mul_le_mul_of_nonneg_right a X0
    _ = _ := by ring
theorem mul_mul_le_abs_mul_mul {C p g X : ℝ} (h : p ≤ g) (p0 : 0 ≤ p) (X0 : 0 ≤ X) : C * p * X ≤ |C| * X * g := by
  have a : C * p ≤ |C| * g := mul_le_mul (le_abs_self C) h p0 (abs_nonneg C)
  calc C * p * X ≤ |C| * g * X := mul_le_mul_of_nonneg_right a X0
    _ = _ := by ring

theorem lp_of {W : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {w : ℂ → ArchimedeanGL₃ K n → ℂ} (hW : FT W) (hw : FT w) (x : ArchimedeanGL₃ K (n + 1)) (R : ℝ) :
    ∃ r : ℕ, EntireFamilyPairBounds (Metric.ball 0 R) (fun τ g => W τ (eI K (n + 1) * g * x)) w r := by
  obtain ⟨r1, h1⟩ := hW.bd R
  obtain ⟨r2, h2⟩ := hw.bd R
  refine ⟨max r1 r2, fun τ => (hW.cont τ).comp ((continuous_const.mul continuous_id).mul continuous_const), hw.cont,
    fun g => hW.hol _, hw.hol, fun τ u g hu => ?_, fun τ u g hu => NE_norm (hw.ne τ) hu g, fun N => ?_, ?_⟩
  · show ‖W τ (eI K (n + 1) * (u * g) * x)‖ = _
    rw [eI_mul_mul_eq_conj_mul, NE_norm (hW.ne τ) (unipotent_conj_alternatingSign hu)]
  · obtain ⟨C, B, hC⟩ := h1 N
    refine ⟨|C| * ht (eI K (n + 1)) ^ (max r1 r2) * ht x ^ B, fun τ hτ g => ?_⟩
    have hτ' : ‖τ‖ ≤ R := by simpa using (Metric.mem_ball.1 hτ).le
    have := hC τ hτ' (eI K (n + 1) * g) x
    rw [rootGauge_triangularNormOne_mul isTriangularNormOneDiagonal_alternatingSign] at this
    refine this.trans ?_
    have e0 := ht_pos (eI K (n + 1))
    have g0 := ht_pos g
    have x0 := ht_pos x
    have a1 : ht (eI K (n + 1) * g) ^ r1 ≤ (ht (eI K (n + 1)) * ht g) ^ max r1 r2 :=
      (pow_ht_mono _ (le_max_left _ _)).trans (by have := ht_pos (eI K (n + 1) * g); gcongr; exact ht_mul _ _)
    rw [mul_pow] at a1
    exact mul_mul_le_abs_mul_mul_mul a1 (pow_nonneg (ht_pos _).le _) (pow_nonneg x0.le _)
  · obtain ⟨C, B, hC⟩ := h2 0
    refine ⟨|C| * ht (1 : ArchimedeanGL₃ K n) ^ B, fun τ hτ g => ?_⟩
    have hτ' : ‖τ‖ ≤ R := by simpa using (Metric.mem_ball.1 hτ).le
    have := hC τ hτ' g 1
    rw [mul_one, pow_zero, mul_one] at this
    refine this.trans ?_
    have o := ht_pos (1 : ArchimedeanGL₃ K n)
    have g0 := ht_pos g
    have := mul_mul_le_abs_mul_mul (C := C) (pow_ht_mono g (le_max_right r1 r2)) (pow_nonneg g0.le r2) (pow_nonneg o.le B)
    exact this

theorem EG_mono_of_le {x x' : ℝ} {A B G : ℂ → ℂ} (h : IsEntireGluing x A B G) (hx : x ≤ x') : IsEntireGluing x' A B G :=
  ⟨h.1, fun s => ⟨fun hs => (h.2.1 s).1 (by linarith), fun hs => (h.2.1 s).2 (by linarith)⟩, h.2.2⟩

theorem EG_const_mul {x : ℝ} {A B G : ℂ → ℂ} (c : ℂ) (h : IsEntireGluing x A B G) :
    IsEntireGluing x (fun s => c * A s) (fun s => c * B s) (fun s => c * G s) := by
  refine ⟨(differentiable_const c).mul h.1, fun s => ⟨fun hs => by simp only [(h.2.1 s).1 hs], fun hs => by simp only [(h.2.1 s).2 hs]⟩, fun b => ?_⟩
  obtain ⟨C, hC⟩ := h.2.2 b
  refine ⟨‖c‖ * |C| + |C|, fun s hs => ?_⟩
  have y2 := sq_nonneg s.im
  have c0 := norm_nonneg c
  have a0 := abs_nonneg C
  have e1 : Real.exp (C * s.im ^ 2) ≤ Real.exp ((‖c‖ * |C| + |C|) * s.im ^ 2) := Real.exp_le_exp.2 (by
    gcongr
    nlinarith [le_abs_self C, mul_nonneg c0 a0])
  have e0 := Real.exp_pos ((‖c‖ * |C| + |C|) * s.im ^ 2)
  rw [norm_mul]
  calc ‖c‖ * ‖G s‖ ≤ ‖c‖ * (|C| * Real.exp ((‖c‖ * |C| + |C|) * s.im ^ 2)) := by
        gcongr
        refine (hC s hs).trans ?_
        calc C * Real.exp (C * s.im ^ 2) ≤ |C| * Real.exp (C * s.im ^ 2) := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
    _ = (‖c‖ * |C|) * Real.exp ((‖c‖ * |C| + |C|) * s.im ^ 2) := by ring
    _ ≤ _ := by gcongr; linarith

theorem lp_link (hL : Link) {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) (c3 : C3 K) {F : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {f : ℂ → ArchimedeanGL₃ K n → ℂ} {r : ℕ}
    {R : ℝ} (h : EntireFamilyPairBounds (Metric.ball 0 R) F f r) {aa bb : ℂ → ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hn : V.Nonempty)
    (hVU : V ⊆ Metric.ball 0 R) (as : ∀ τ, Differentiable ℂ (aa · τ)) (bs : ∀ τ, Differentiable ℂ (bb · τ))
    (at' : ∀ s, Differentiable ℂ (aa s)) (bt : ∀ s, Differentiable ℂ (bb s))
    (gr : ∀ R' : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ∀ τ ∈ Metric.ball (0 : ℂ) R, ‖aa s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s τ‖ ≤ C * Real.exp (C * |s.im|))
    (hG : ∀ τ ∈ V, ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (F τ) (f τ) s * aa s τ) (fun s => DualZetaIntegral₃ νs (F τ) (f τ) (1 - s) * bb s τ) G) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ IsUniformlyDominatedFamily νs adI (fun τ => ArchimedeanZetaIntegrand₂ (F τ) (f τ)) (Metric.ball 0 R) x ∧ IsUniformlyDominatedFamily νs adI (fun τ => DualZetaIntegrand (F τ) (f τ)) (Metric.ball 0 R) x ∧
      ∀ τ ∈ Metric.ball (0 : ℂ) R, ∃ G, IsEntireGluing x (fun s => PsI νs (F τ) (f τ) s * aa s τ) (fun s => DualZetaIntegral₃ νs (F τ) (f τ) (1 - s) * bb s τ) G := by
  obtain ⟨x₀, p0, d1, d2⟩ := lp_dom c2 c3 h
  have x1 : x₀ ≤ max x₀ (1 / 4) := le_max_left _ _
  refine ⟨max x₀ (1 / 4), le_max_right _ _, dom_mono d1 x1, dom_mono d2 x1, ?_⟩
  refine link_line hL (fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h) RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable Metric.isOpen_ball (convex_ball _ _) hV hn hVU
    (le_trans p0 x1) (measurable_zetaIntegrand₂ h) (measurable_dualZetaIntegrand c3 h) (fun g => (differentiable_zetaIntegrand h g).differentiableOn) (fun g => (differentiable_dualZetaIntegrand c3 h g).differentiableOn)
    (dom_mono d1 x1) (dom_mono d2 x1) (fun τ _ => as τ) (fun τ _ => bs τ) (fun s => (at' s).differentiableOn)
    (fun s => (bt s).differentiableOn) gr fun τ hτ => ?_
  obtain ⟨G, hG'⟩ := hG τ hτ
  exact ⟨G, EG_mono_of_le hG' (le_max_right _ _)⟩
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

def IsHolomorphicBoundedOnStrips (Z : ℂ → ℂ) (a' : ℝ) : Prop := DifferentiableOn ℂ Z {s | a' < s.re} ∧
  ∀ a b : ℝ, a' < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z s‖ ≤ C

theorem mellin_holomorphic_boundedOnStrips {νs : Measure (ArchimedeanGL₃ K n)} {P : ArchimedeanGL₃ K n → ℂ} {x : ℝ} (hP : IsUniformlyDominatedFamily νs adI (fun _ => P) {0} x) (Pm : Measurable P) :
    IsHolomorphicBoundedOnStrips (MellinIntegral₂ νs adI P) x := by
  refine ⟨mellin_differentiableOn_halfPlane (fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h) RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable hP (fun _ => Pm) (mem_singleton 0), fun a b xa => ?_⟩
  obtain ⟨C, hC⟩ := mellin_bounded_on_vertical_strip (fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h) hP (fun _ => Pm) a b xa
  exact ⟨C, hC 0 (mem_singleton 0)⟩

theorem str_of {c : Par K (n + 1)} {c' : Par K n}
    (small : ∀ i j, (∀ w, |(c.1 w i + c'.1 w j).re| < 1 / 4) ∧ ∀ w, |(c.2 w i + c'.2 w j).re| < 1 / 4) (σ : ℝ) (hσ : 1 / 4 < σ) :
    Str 0 ⊤ (σ : ℂ) c c' ∧ Str 0 ⊤ (σ : ℂ) (dl c) (dl c') := by
  have low : ∀ t : ℝ, |t| < 1 / 4 → ((0 : EReal) < ((σ + t : ℝ) : EReal) ∧ ((0 : EReal) < ((σ - t : ℝ) : EReal))) := fun t ht => by
    have := abs_lt.1 ht
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < σ + t), by exact_mod_cast (by linarith : (0 : ℝ) < σ - t)⟩
  refine ⟨fun i j => ⟨fun w => ⟨?_, EReal.coe_lt_top _⟩, fun w => ⟨?_, EReal.coe_lt_top _⟩⟩,
    fun i j => ⟨fun w => ⟨?_, EReal.coe_lt_top _⟩, fun w => ⟨?_, EReal.coe_lt_top _⟩⟩⟩
  · have := (low _ ((small i j).1 w)).1
    convert this using 2
    simp; ring
  · have := (low _ ((small i j).2 w)).1
    convert this using 2
    simp; ring
  · have := (low _ ((small i.rev j.rev).1 w)).2
    convert this using 2
    simp [dl]; ring
  · have := (low _ ((small i.rev j.rev).2 w)).2
    convert this using 2
    simp [dl]; ring

theorem sharp {νs : Measure (ArchimedeanGL₃ K n)} (c1 : C1 νs) (c3 : C3 K) {c : Par K (n + 1)} {c' : Par K n} {F : ArchimedeanGL₃ K (n + 1) → ℂ} {f : ArchimedeanGL₃ K n → ℂ}
    (Fc : Continuous F) (fc : Continuous f) (hF : ∀ N : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * simpleRootProduct g ^ N ≤ C * phI c g)
    (hf : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * phI c' g)
    (small : ∀ i j, (∀ w, |(c.1 w i + c'.1 w j).re| < 1 / 4) ∧ ∀ w, |(c.2 w i + c'.2 w j).re| < 1 / 4) :
    IsHolomorphicBoundedOnStrips (PsI νs F f) (1 / 4) ∧ IsHolomorphicBoundedOnStrips (DualZetaIntegral₃ νs F f) (1 / 4) := by
  have d1 : IsUniformlyDominatedFamily νs adI (fun _ => ArchimedeanZetaIntegrand₂ F f) {0} (1 / 4) :=
    dom_sharp c1 hF hf fun σ hσ => (str_of small σ hσ).1
  have hF' : ∀ N : ℕ, ∃ C : ℝ, ∀ g, ‖TotallyRealFunctoriality.dualWhittakerArchimedean F g‖ * simpleRootProduct g ^ N ≤ C * phI (dl c) g := fun N => by
    obtain ⟨C, hC⟩ := hF N
    refine ⟨C, fun g => ?_⟩
    have := hC (ArchimedeanAntidiagonal K (n + 1) * tI g)
    rwa [(c3 _ c g).1, (c3 _ c g).2] at this
  have hf' : ∃ C : ℝ, ∀ g, ‖TotallyRealFunctoriality.dualWhittakerArchimedean f (TotallyRealFunctoriality.sgI K n * g)‖ ≤ C * phI (dl c') g := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun g => ?_⟩
    have := hC (ArchimedeanAntidiagonal K n * tI (TotallyRealFunctoriality.sgI K n * g))
    rwa [(c3 _ c' _).1, gauge_triangularNormOne_mul isTriangularNormOneDiagonal_sign] at this
  have d2 : IsUniformlyDominatedFamily νs adI (fun _ => DualZetaIntegrand F f) {0} (1 / 4) :=
    dom_sharp c1 hF' hf' fun σ hσ => (str_of small σ hσ).2
  have m1 : Measurable (ArchimedeanZetaIntegrand₂ F f) := ((Fc.comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).mul fc).measurable
  have m2 : Measurable (DualZetaIntegrand F f) := (((continuous_tilde Fc).comp (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).mul
    ((continuous_tilde fc).comp (continuous_const.mul continuous_id))).measurable
  exact ⟨mellin_holomorphic_boundedOnStrips d1 m1, mellin_holomorphic_boundedOnStrips d2 m2⟩

theorem strip_eq {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ᶠ s in codiscrete ℂ, s ∈ U → f s = g s) : ∀ s ∈ U, f s = g s := fun t ht => by
  have h1 := ev_cod.1 h t
  have h2 : ∀ᶠ z in 𝓝[≠] t, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds ht)
  have c1 : Tendsto f (𝓝[≠] t) (𝓝 (f t)) := ((hf.continuousAt (hU.mem_nhds ht)).tendsto).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto g (𝓝[≠] t) (𝓝 (g t)) := ((hg.continuousAt (hU.mem_nhds ht)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (c1.congr' (by filter_upwards [h1, h2] with z a b using a b)) c2

theorem strip_open (a' : ℝ) : IsOpen {s : ℂ | a' < s.re ∧ s.re < 1 - a'} :=
  (half_open a').inter (isOpen_lt Complex.continuous_re continuous_const)

theorem refl_diff {Z : ℂ → ℂ} {a' : ℝ} (h : DifferentiableOn ℂ Z {s | a' < s.re}) :
    DifferentiableOn ℂ (fun s => Z (1 - s)) {s | a' < s.re ∧ s.re < 1 - a'} :=
  h.comp (by fun_prop) fun s hs => by
    have := hs.2
    show a' < (1 - s).re
    simp only [Complex.sub_re, Complex.one_re]; linarith

theorem rel_id {Z Zd aa bb T : ℂ → ℂ} {a' : ℝ} (hZ : IsHolomorphicBoundedOnStrips Z a') (hZd : IsHolomorphicBoundedOnStrips Zd a') (as : Differentiable ℂ aa) (bs : Differentiable ℂ bb)
    {z : ℂ} (bz : bb z ≠ 0) (hT : MeromorphicEq (fun s => aa s / bb s) T)
    (E : ∀ s : ℂ, a' < s.re → s.re < 1 - a' → Zd (1 - s) = T s * Z s) :
    ∀ s : ℂ, a' < s.re → s.re < 1 - a' → Z s * aa s = Zd (1 - s) * bb s := by
  have := strip_eq (f := fun s => Z s * aa s) (g := fun s => Zd (1 - s) * bb s) (strip_open a')
    (((hZ.1.mono fun s hs => hs.1).mul as.differentiableOn).continuousOn (𝕜 := ℂ))
    (((refl_diff hZd.1).mul bs.differentiableOn).continuousOn (𝕜 := ℂ)) ?_
  · exact fun s h1 h2 => this s ⟨h1, h2⟩
  · filter_upwards [hT, (isMeromorphicNowhereLocallyZero_of_entire bs bz).ne] with s h1 h2 hs
    rw [E s hs.1 hs.2, ← h1]
    field_simp

theorem cross {a b a2 b2 T : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (ha2 : Differentiable ℂ a2) (hb2 : Differentiable ℂ b2)
    {z z2 : ℂ} (bz : b z ≠ 0) (bz2 : b2 z2 ≠ 0) (h1 : MeromorphicEq (fun s => a s / b s) T) (h2 : MeromorphicEq (fun s => a2 s / b2 s) T) :
    ∀ s, a s * b2 s = a2 s * b s := by
  have := strip_eq (U := univ) (f := fun s => a s * b2 s) (g := fun s => a2 s * b s) isOpen_univ
    (ha.mul hb2).continuous.continuousOn (ha2.mul hb).continuous.continuousOn ?_
  · exact fun s => this s (mem_univ _)
  · filter_upwards [h1, h2, (isMeromorphicNowhereLocallyZero_of_entire hb bz).ne, (isMeromorphicNowhereLocallyZero_of_entire hb2 bz2).ne] with s p q r t _
    have := p.trans q.symm
    field_simp at this
    exact this.trans (mul_comm _ _)

theorem block_step (hL : Link) {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) (c3 : C3 K) {W : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {w : ℂ → ArchimedeanGL₃ K n → ℂ}
    (hW : FT W) (hw : FT w) (x : ArchimedeanGL₃ K (n + 1)) {aa bb : ℂ → ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hn : V.Nonempty)
    (hVU : V ⊆ Metric.ball 0 2) (as : ∀ τ, Differentiable ℂ (aa · τ)) (bs : ∀ τ, Differentiable ℂ (bb · τ))
    (at' : ∀ s, Differentiable ℂ (aa s)) (bt : ∀ s, Differentiable ℂ (bb s))
    (gr : ∀ R' : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ∀ τ ∈ Metric.ball (0 : ℂ) 2, ‖aa s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s τ‖ ≤ C * Real.exp (C * |s.im|))
    (hG : ∀ τ ∈ V, ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => W τ (eI K (n + 1) * g * x)) (w τ) s * aa s τ)
      (fun s => DualZetaIntegral₃ νs (fun g => W τ (eI K (n + 1) * g * x)) (w τ) (1 - s) * bb s τ) G)
    (hZ : IsHolomorphicBoundedOnStrips (PsI νs (fun g => W 1 (eI K (n + 1) * g * x)) (w 1)) (1 / 4)) (hZd : IsHolomorphicBoundedOnStrips (DualZetaIntegral₃ νs (fun g => W 1 (eI K (n + 1) * g * x)) (w 1)) (1 / 4))
    {a2 b2 : ℂ → ℂ} (ha2 : Differentiable ℂ a2) (hb2 : Differentiable ℂ b2) (cr : ∀ s, aa s 1 * b2 s = a2 s * bb s 1) {z : ℂ} (bz : bb z 1 ≠ 0)
    (gr2 : ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ‖a2 s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖b2 s‖ ≤ C * Real.exp (C * |s.im|)) :
    ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => W 1 (eI K (n + 1) * g * x)) (w 1) s * a2 s)
      (fun s => DualZetaIntegral₃ νs (fun g => W 1 (eI K (n + 1) * g * x)) (w 1) (1 - s) * b2 s) G := by
  obtain ⟨r, hr⟩ := lp_of hW hw x 2
  obtain ⟨x₁, -, -, -, H⟩ := lp_link hL c2 c3 hr hV hn hVU as bs at' bt gr hG
  obtain ⟨G, hG1⟩ := H 1 (by simp)
  exact glue (by norm_num) le_rfl hZ.1 hZd.1 hZ.2 hZd.2 ha2 hb2 gr2
    (functional_equation_change_of_factors hG1 hZ.1 hZd.1 (as 1) (bs 1) cr bz ha2 hb2)
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem dom_at {X : Type} [MeasurableSpace X] {ν : Measure X} {ad : X → ℝ} {P : ℂ → X → ℂ} {U : Set ℂ} {x : ℝ} {τ : ℂ}
    (h : IsUniformlyDominatedFamily ν ad P U x) (hτ : τ ∈ U) : IsUniformlyDominatedFamily ν ad (fun _ => P τ) {0} x := fun a b xa ab => by
  obtain ⟨D, i1, i2, hb⟩ := h a b xa ab
  exact ⟨D, i1, i2, fun _ _ g => hb τ hτ g⟩

theorem EG_one_sub_swap {x : ℝ} {A B G : ℂ → ℂ} (h : IsEntireGluing x A B G) :
    IsEntireGluing (x + 1) (fun s => B (1 - s)) (fun s => A (1 - s)) (fun s => G (1 - s)) := by
  refine ⟨h.1.comp (by fun_prop), fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun b => ?_⟩
  · exact (h.2.1 (1 - s)).2 (by simp; linarith)
  · exact (h.2.1 (1 - s)).1 (by simp; linarith)
  · obtain ⟨C, hC⟩ := h.2.2 (b + 1)
    refine ⟨C, fun s hs => ?_⟩
    have := hC (1 - s) (by
      have := abs_le.1 hs
      simp only [Complex.sub_re, Complex.one_re]
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    simpa using this

theorem arch_final {νs : Measure (ArchimedeanGL₃ K n)} {F f} {α x T : ℝ} {aa bb G : ℂ → ℂ}
    (hG : IsEntireGluing x (fun s => PsI νs F f s * aa s) (fun s => DualZetaIntegral₃ νs F f (1 - s) * bb s) G)
    (dP : IsUniformlyDominatedFamily νs adI (fun _ => ArchimedeanZetaIntegrand₂ F f) {0} x) (dQ : IsUniformlyDominatedFamily νs adI (fun _ => DualZetaIntegrand F f) {0} x)
    (mP : Measurable (ArchimedeanZetaIntegrand₂ F f)) (mQ : Measurable (DualZetaIntegrand F f)) (as : Differentiable ℂ aa) (bs : Differentiable ℂ bb)
    (an : ∀ s : ℂ, α < s.re → aa s ≠ 0) (bn : ∀ s : ℂ, s.re < 1 - α → bb s ≠ 0)
    (ia : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (ib : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(bb s)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (pa : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s / aa s‖ ≤ C * |s.im| ^ N)
    (pb : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖aa s / bb s‖ ≤ C * |s.im| ^ N) :
    ∃ M Md, TotallyRealFunctoriality.Cont νs α F f M ∧ TotallyRealFunctoriality.Cont νs α (TotallyRealFunctoriality.dualWhittakerArchimedean F) (fun h => TotallyRealFunctoriality.dualWhittakerArchimedean f (TotallyRealFunctoriality.sgI K n * h)) Md ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = aa s / bb s * M s := by
  have hp := fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos (K := K) (n := n) h
  have hm := RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂ (K := K) (n := n) |>.measurable
  have Zb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖PsI νs F f s‖ ≤ C := fun a b xa => by
    obtain ⟨C, hC⟩ := mellin_bounded_on_vertical_strip hp dP (fun _ => mP) a b xa
    exact ⟨C, hC 0 (mem_singleton 0)⟩
  have Zdb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖DualZetaIntegral₃ νs F f s‖ ≤ C := fun a b xa => by
    obtain ⟨C, hC⟩ := mellin_bounded_on_vertical_strip hp dQ (fun _ => mQ) a b xa
    exact ⟨C, hC 0 (mem_singleton 0)⟩
  obtain ⟨d1, g1⟩ := continuation_polynomial_growth_in_strips hG Zb Zdb as an ia pa
  have hG' := EG_one_sub_swap hG
  simp only [sub_sub_cancel] at hG'
  have bs' : Differentiable ℂ fun s => bb (1 - s) := bs.comp (by fun_prop)
  obtain ⟨d2, g2⟩ := continuation_polynomial_growth_in_strips (Z := DualZetaIntegral₃ νs F f) (Zd := PsI νs F f) (aa := fun s => bb (1 - s)) (bb := fun s => aa (1 - s)) (α := α) (T := T) hG'
    (fun a b xa => Zdb a b (by linarith)) (fun a b xa => Zb a b (by linarith)) bs'
    (fun s hs => bn _ (by simp; linarith))
    (fun a b => by
      obtain ⟨C, hC⟩ := ib (1 - b) (1 - a)
      refine ⟨C, fun s h1 h2 h3 => ?_⟩
      have := hC (1 - s) (by simp; linarith) (by simp; linarith) (by simpa using h3)
      simpa using this)
    (fun σ => by
      obtain ⟨C, N, hC⟩ := pb (1 - σ)
      refine ⟨C, N, fun s h1 h2 => ?_⟩
      have := hC (1 - s) (by simp [h1]) (by simpa using h2)
      simpa using this)
  refine ⟨fun s => G s / aa s, fun s => G (1 - s) / bb (1 - s), ⟨d1, g1, max x α + 1, fun s hs => ?_⟩, ⟨d2, g2, max (x + 1) α + 1, fun s hs => ?_⟩, fun s h1 h2 => ?_⟩
  · have h1 : x < s.re := by linarith [le_max_left x α]
    have h2 : α < s.re := by linarith [le_max_right x α]
    refine ⟨integrable_mellinIntegrand hp hm dP (fun _ => mP) (mem_singleton 0) h1, ?_⟩
    show G s / aa s = PsI νs F f s
    rw [(hG.2.1 s).1 h1]
    field_simp [an s h2]
  · have h1 : x + 1 < s.re := by linarith [le_max_left (x + 1) α]
    have h2 : α < s.re := by linarith [le_max_right (x + 1) α]
    refine ⟨integrable_mellinIntegrand hp hm dQ (fun _ => mQ) (mem_singleton 0) (by linarith), ?_⟩
    show G (1 - s) / bb (1 - s) = DualZetaIntegral₃ νs F f s
    have e : G (1 - s) = DualZetaIntegral₃ νs F f s * bb (1 - s) := (hG'.2.1 s).1 h1
    rw [e]
    field_simp [bn (1 - s) (by simp; linarith)]
  · have a0 := an s h1
    have b0 := bn s h2
    simp only [sub_sub_cancel]
    field_simp
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConeParameterPoint
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem st_le (k : Fin m → ℕ) (i : Fin m) : (st k i).val ≤ i.val := by
  unfold st
  split_ifs with h
  · have := h.choose_spec.1
    omega
  · exact le_rfl

theorem le_st (k : Fin m → ℕ) (i : Fin m) : i.val ≤ (st k i).val + 1 := by
  unfold st
  split_ifs with h
  · have := h.choose_spec.1
    omega
  · omega

def Cap (k : RP K → Fin m → ℕ) : Set (Par K m) :=
  {c | ∀ i, (∀ w, |((cn k c).1 w i).re| < 1 / 8) ∧ ∀ w, |(c.2 w i).re| < 1 / 8}

theorem isOpen_blockCone (k : RP K → Fin m → ℕ) : IsOpen (BlockParameterCone₂ k) := by
  have e : BlockParameterCone₂ k = ⋂ (i : Fin m) (j : Fin m), ⋂ (_ : i < j),
      ((⋂ w, ⋂ (_ : st (k w) i ≠ st (k w) j), {c : Par K m | (c.1 w (st (k w) j)).re < (c.1 w (st (k w) i)).re}) ∩
        ⋂ w, {c : Par K m | (c.2 w j).re < (c.2 w i).re}) := by
    ext c
    simp only [BlockParameterCone₂, cn, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    (isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => ?_).inter (isOpen_iInter_of_finite fun w => ?_)
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isOpen_Cap (k : RP K → Fin m → ℕ) : IsOpen (Cap k) := by
  have e : Cap k = ⋂ i : Fin m, ((⋂ w, {c : Par K m | |(c.1 w (st (k w) i)).re| < 1 / 8}) ∩
      ⋂ w, {c : Par K m | |(c.2 w i).re| < 1 / 8}) := by
    ext c
    simp only [Cap, cn, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine isOpen_iInter_of_finite fun i =>
    (isOpen_iInter_of_finite fun w => ?_).inter (isOpen_iInter_of_finite fun w => ?_)
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

def pt (K : Type) [Field K] [NumberField K] (m : ℕ) : Par K m :=
  (fun _ i => ((-((i.val : ℝ) / (8 * (m + 1))) : ℝ) : ℂ), fun _ i => ((-((i.val : ℝ) / (8 * (m + 1))) : ℝ) : ℂ))

theorem small (i : Fin m) : |(-((i.val : ℝ) / (8 * (m + 1))))| < 1 / 8 := by
  have hm : (0 : ℝ) < 8 * (m + 1) := by positivity
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.2
  rw [abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hm]
  nlinarith

theorem mono {i j : Fin m} (h : i.val < j.val) : -((j.val : ℝ) / (8 * (m + 1))) < -((i.val : ℝ) / (8 * (m + 1))) := by
  have hm : (0 : ℝ) < 8 * (m + 1) := by positivity
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  exact neg_lt_neg (div_lt_div_of_pos_right hij hm)

theorem pt1 (w : RP K) (i : Fin m) : ((pt K m).1 w i).re = -((i.val : ℝ) / (8 * (m + 1))) := Complex.ofReal_re _

theorem pt2 (w : CP K) (i : Fin m) : ((pt K m).2 w i).re = -((i.val : ℝ) / (8 * (m + 1))) := Complex.ofReal_re _

theorem pt_mem (k : RP K → Fin m → ℕ) : pt K m ∈ BlockParameterCone₂ k ∩ Cap k := by
  refine ⟨fun i j hij => ⟨fun w hne => ?_, fun w => ?_⟩, fun i => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have h1 := st_le (k w) i
    have h2 := le_st (k w) j
    have h3 : i.val < j.val := hij
    have h4 : (st (k w) i).val ≠ (st (k w) j).val := fun h => hne (Fin.ext h)
    change ((pt K m).1 w (st (k w) j)).re < ((pt K m).1 w (st (k w) i)).re
    rw [pt1, pt1]
    exact mono (by omega)
  · rw [pt2, pt2]
    exact mono hij
  · change |((pt K m).1 w (st (k w) i)).re| < 1 / 8
    rw [pt1]
    exact small _
  · rw [pt2]
    exact small i

end UnitaryWhittaker.ConeParameterPoint
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.ConeParameterPoint
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)

theorem exists_open_block_parameter_set : ExistsOpenBlockParameterSet := by
  intro K _ _ m k S φ hS hφ ⟨c₀, hc₀⟩
  have oU : IsOpen (BlockParameterCone₂ k ∩ Cap k) := (isOpen_blockCone k).inter (isOpen_Cap k)
  have oN : IsOpen {c | φ c ≠ 0} := isOpen_ne_fun hφ.continuous continuous_const
  have ne : (BlockParameterCone₂ k ∩ Cap k ∩ {c | φ c ≠ 0}).Nonempty := by
    by_contra h
    have h0 : ∀ μ ∈ BlockParameterCone₂ k ∩ Cap k, φ μ = 0 := fun μ hμ => by
      by_contra hn
      exact h ⟨μ, hμ, hn⟩
    exact hc₀ (idThm isOpen_univ convex_univ hφ.differentiableOn oU ⟨_, pt_mem k⟩ (subset_univ _) h0 c₀ (mem_univ _))
  obtain ⟨V, hV, oV, nV, sV⟩ := hS _ (fun c hc => hc.1.1) (oU.inter oN) ne
  exact ⟨V, oV, nV, sV, fun c hc => (hV hc).1.1, fun c hc => (hV hc).2, fun c hc => (hV hc).1.2⟩

theorem trP : SmoothingRightTranslation := by
  intro K _ _ m lN ν a x hν ha
  have := hν
  refine ⟨fun M => a ((glL (RP K) (CP K) m).r x⁻¹ * M), LocalHarmonicAnalysis.StrongMultiplicityOne₂.test_l ha x⁻¹, fun f g => ?_⟩
  have key : ∀ h, RightConvolution₃ ν (fun y => a (rI y)) f (h * x) =
      RightConvolution₃ ν (fun y => a ((glL (RP K) (CP K) m).r x⁻¹ * rI y)) f h := by
    intro h
    unfold RightConvolution₃
    rw [← integral_mul_left_eq_self (fun y => a (rI y) * f (h * x * y)) x⁻¹]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e : h * x * (x⁻¹ * y) = h * y := by group
    have e2 : rI (x⁻¹ * y) = (glL (RP K) (CP K) m).r x⁻¹ * rI y := map_mul rI _ _
    simp only [e, e2]
  unfold Jac
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : ArchimedeanAntidiagonal K m * u.1 * (g * x) = ArchimedeanAntidiagonal K m * u.1 * g * x := by group
  simp only [e, key]
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace HolomorphicFamilyLeadingTerm
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)

theorem norm_dslope_le_of_sphere_bound {h : ℂ → ℂ} (hd : Differentiable ℂ h) {R M : ℝ} (hR : 1 ≤ R) (h0 : h 0 = 0)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖h z‖ ≤ M) {τ : ℂ} (hτ : ‖τ‖ ≤ R) : ‖dslope h 0 τ‖ ≤ M := by
  have Rp : 0 < R := by linarith
  have hD : Differentiable ℂ (dslope h 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact hd
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 R) Metric.isBounded_ball
    hD.diffContOnCl ?_ ?_
  · intro z hz
    rw [frontier_ball _ Rp.ne'] at hz
    have hn : ‖z‖ = R := by simpa using hz
    have z0 : z ≠ 0 := by
      intro e; rw [e, norm_zero] at hn; linarith
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hb z hn)
    rw [dslope_of_ne _ z0, slope_def_field, h0, sub_zero, sub_zero, norm_div, hn]
    exact (div_le_self (norm_nonneg _) hR).trans (hb z hn)
  · rw [closure_ball _ Rp.ne']
    simpa using hτ

theorem lipschitz_norm_dslope_sub_dslope_zero_le {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : h 0 = 0) {M : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖h z‖ ≤ M) {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖dslope h 0 τ - dslope h 0 0‖ ≤ ‖τ‖ * (2 * M) := by
  have hD : Differentiable ℂ (dslope h 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact hd
  have b1 : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖dslope h 0 z‖ ≤ M := fun z hz =>
    norm_dslope_le_of_sphere_bound hd (R := 2) (by norm_num) h0 (fun y hy => hb y hy.le) hz
  have hd2 : Differentiable ℂ fun z => dslope h 0 z - dslope h 0 0 := hD.sub_const _
  have b2 := norm_dslope_le_of_sphere_bound hd2 (R := 1) (M := 2 * M) le_rfl (by simp) (fun z hz => by
    have := norm_sub_le (dslope h 0 z) (dslope h 0 0)
    have a := b1 z (by linarith)
    have b := b1 0 (by simp)
    linarith) hτ
  have e := sub_smul_dslope (fun z => dslope h 0 z - dslope h 0 0) 0 τ
  simp only [sub_zero, smul_eq_mul, sub_self] at e
  rw [← e, norm_mul]
  exact mul_le_mul_of_nonneg_left b2 (norm_nonneg _)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem ht_c : Continuous (ht : ArchimedeanGL₃ K m → ℝ) := by
  have c : Continuous (rI : ArchimedeanGL₃ K m → ArchimedeanMatrixAlgebra₂ K m) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).emb.continuous
  unfold ht
  exact (continuous_const.add c.norm).add (c.comp continuous_inv).norm

def ParameterDslope (W : ℂ → ArchimedeanGL₃ K m → ℂ) (τ : ℂ) (g : ArchimedeanGL₃ K m) : ℂ := dslope (W · g) 0 τ

theorem eq_mul_parameterDslope {W : ℂ → ArchimedeanGL₃ K m → ℂ} (h0 : ∀ g, W 0 g = 0) (τ : ℂ) (g : ArchimedeanGL₃ K m) : W τ g = τ * ParameterDslope W τ g := by
  have e := sub_smul_dslope (W · g) 0 τ
  simp only [sub_zero, smul_eq_mul, h0] at e
  exact e.symm

theorem Dv_eq_inv_mul_of_ne_zero {W : ℂ → ArchimedeanGL₃ K m → ℂ} (h0 : ∀ g, W 0 g = 0) {τ : ℂ} (hτ : τ ≠ 0) (g : ArchimedeanGL₃ K m) :
    ParameterDslope W τ g = τ⁻¹ * W τ g := by
  rw [eq_mul_parameterDslope h0 τ g, inv_mul_cancel_left₀ hτ]

theorem ft_parameterDslope {W : ℂ → ArchimedeanGL₃ K m → ℂ} (hW : FT W) (h0 : ∀ g, W 0 g = 0) : FT (ParameterDslope W) where
  hol g := by
    show Differentiable ℂ (dslope (W · g) 0)
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact hW.hol g
  cont τ := by
    by_cases hτ : τ = 0
    · subst hτ
      obtain ⟨r, hr⟩ := hW.bd 2
      obtain ⟨C, B, hC⟩ := hr 0
      set Φ : ArchimedeanGL₃ K m → ℝ := fun g => C * ht g ^ r * ht (1 : ArchimedeanGL₃ K m) ^ B with hΦ
      have cΦ : Continuous Φ := (continuous_const.mul (ht_c.pow r)).mul continuous_const
      have bΦ : ∀ g z, ‖z‖ ≤ 2 → ‖W z g‖ ≤ Φ g := fun g z hz => by
        have := hC z hz g 1
        simpa using this
      have T : TendstoLocallyUniformly (fun (n : ℕ) g => ParameterDslope W ((n + 1 : ℂ)⁻¹) g) (ParameterDslope W 0) atTop := by
        rw [Metric.tendstoLocallyUniformly_iff]
        intro ε hε g₁
        have Mp : 0 < Φ g₁ + 1 := by
          have := (norm_nonneg _).trans (bΦ g₁ 0 (by simp))
          linarith
        refine ⟨{g | Φ g < Φ g₁ + 1}, (cΦ.tendsto g₁).eventually_lt_const (lt_add_one _), ?_⟩
        have L : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * (Φ g₁ + 1))) atTop (𝓝 (0 * (2 * (Φ g₁ + 1)))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
        rw [zero_mul] at L
        filter_upwards [L.eventually_lt_const hε] with n hn y hy
        have nn : ‖((n + 1 : ℂ))⁻¹‖ = 1 / ((n : ℝ) + 1) := by
          rw [norm_inv, one_div]
          congr 1
          have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_natCast]; push_cast; rfl
        have le1 : ‖((n + 1 : ℂ))⁻¹‖ ≤ 1 := by
          rw [nn, div_le_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have l := lipschitz_norm_dslope_sub_dslope_zero_le (hW.hol y) (h0 y) (M := Φ g₁ + 1) (fun z hz => (bΦ y z hz).trans hy.le) le1
        rw [dist_comm, dist_eq_norm]
        refine lt_of_le_of_lt l ?_
        rw [nn]; exact hn
      refine T.continuous (.of_forall fun n => ?_)
      have ne : ((n + 1 : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast n.succ_ne_zero)
      have : ParameterDslope W ((n + 1 : ℂ)⁻¹) = fun g => ((n + 1 : ℂ))⁻¹⁻¹ * W ((n + 1 : ℂ)⁻¹) g := by
        funext g; exact Dv_eq_inv_mul_of_ne_zero h0 ne g
      rw [this]
      exact continuous_const.mul (hW.cont _)
    · have : ParameterDslope W τ = fun g => τ⁻¹ * W τ g := by funext g; exact Dv_eq_inv_mul_of_ne_zero h0 hτ g
      rw [this]
      exact continuous_const.mul (hW.cont _)
  ne τ u hu g := by
    have e : (W · (u * g)) = fun z => cb false u * W z g := by
      funext z; exact hW.ne z u hu g
    show dslope (W · (u * g)) 0 τ = cb false u * dslope (W · g) 0 τ
    rw [e]
    by_cases hτ : τ = 0
    · subst hτ
      rw [dslope_same, dslope_same, deriv_const_mul _ ((hW.hol g).differentiableAt)]
    · rw [dslope_of_ne _ hτ, dslope_of_ne _ hτ, slope_def_field, slope_def_field]
      simp only [h0]
      ring
  bd R := by
    obtain ⟨r, hr⟩ := hW.bd (max R 1)
    refine ⟨r, fun N => ?_⟩
    obtain ⟨C, B, hC⟩ := hr N
    refine ⟨C, B, fun τ hτ g x => ?_⟩
    have rp : 0 < simpleRootProduct g ^ N := pow_pos (rootGauge_pos g) N
    have := norm_dslope_le_of_sphere_bound (hW.hol (g * x)) (R := max R 1) (M := C * ht g ^ r * ht x ^ B / simpleRootProduct g ^ N) (le_max_right _ _) (h0 _)
      (fun z hz => by
        rw [le_div_iff₀ rp]
        exact hC z hz.le g x) (hτ.trans (le_max_left _ _))
    rw [le_div_iff₀ rp] at this
    exact this

theorem lead_aux (g₀ : ArchimedeanGL₃ K m) (n : ℕ) : ∀ W : ℂ → ArchimedeanGL₃ K m → ℂ, FT W → analyticOrderAt (W · g₀) 0 = n →
    ∃ (r : ℕ) (V : ℂ → ArchimedeanGL₃ K m → ℂ), FT V ∧ (∀ τ g, W τ g = τ ^ r * V τ g) ∧ ∃ g, V 0 g ≠ 0 := by
  induction n with
  | zero =>
    intro W hW ho
    have an : AnalyticAt ℂ (W · g₀) 0 := (hW.hol g₀).analyticAt 0
    refine ⟨0, W, hW, fun τ g => by simp, g₀, ?_⟩
    exact an.analyticOrderAt_eq_zero.1 (by simpa using ho)
  | succ n ih =>
    intro W hW ho
    by_cases hz : ∃ g, W 0 g ≠ 0
    · exact ⟨0, W, hW, fun τ g => by simp, hz⟩
    · have h0 : ∀ g, W 0 g = 0 := fun g => by
        by_contra h; exact hz ⟨g, h⟩
      have hD := ft_parameterDslope hW h0
      have anD : AnalyticAt ℂ (ParameterDslope W · g₀) 0 := (hD.hol g₀).analyticAt 0
      have e : (W · g₀) = (id : ℂ → ℂ) * (ParameterDslope W · g₀) := by
        funext z; exact eq_mul_parameterDslope h0 z g₀
      have o1 : analyticOrderAt (id : ℂ → ℂ) (0 : ℂ) = 1 := by
        have := (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).analyticOrderAt_eq_natCast (n := 1)
        exact_mod_cast this.2 ⟨fun _ => 1, analyticAt_const, one_ne_zero, .of_forall fun z => by simp⟩
      rw [e, analyticOrderAt_mul analyticAt_id anD, o1] at ho
      have ho' : analyticOrderAt (ParameterDslope W · g₀) 0 = n := by
        generalize analyticOrderAt (ParameterDslope W · g₀) 0 = a at ho
        induction a using ENat.recTopCoe with
        | top => exact absurd ho.symm (by exact_mod_cast ENat.natCast_ne_top (n + 1))
        | coe a =>
          norm_cast at ho ⊢
          omega
      obtain ⟨r, V, hV, hm, hg⟩ := ih _ hD ho'
      refine ⟨r + 1, V, hV, fun τ g => ?_, hg⟩
      rw [eq_mul_parameterDslope h0 τ g, hm τ g, pow_succ]
      ring

end HolomorphicFamilyLeadingTerm
namespace ArchimedeanZetaAssembly
open HolomorphicFamilyLeadingTerm

theorem leadP : DivisionByLeastPower := by
  intro K _ _ m W g₀ hW h1
  have an : AnalyticAt ℂ (W · g₀) 0 := (hW.hol g₀).analyticAt 0
  have hne : analyticOrderAt (W · g₀) 0 ≠ ⊤ := by
    intro ht
    have ev := analyticOrderAt_eq_top.1 ht
    have : (W · g₀) = fun _ => 0 :=
      ((hW.hol g₀).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
        (fun z _ => analyticAt_const) ev
    exact h1 (congrFun this 1)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  exact lead_aux g₀ n W hW hn.symm
end ArchimedeanZetaAssembly
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.WhittakerTranslateFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

def PP (D₁ : RP K → Fin (n + 1) → ℝ) (D₂ : CP K → Fin (n + 1) → ℝ) : ℝ :=
  (∏ w, ∏ i : Fin n, (1 + D₁ w i.castSucc / D₁ w i.succ)) * ∏ w, ∏ i : Fin n, (1 + D₂ w i.castSucc / D₂ w i.succ)

theorem prod_simple (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (if j.val = i.val + 1 then F i j else 1) = ∏ i : Fin n, F i.castSucc i.succ := by
  rw [Fin.prod_univ_castSucc]
  have l : ∏ j : Fin (n + 1), (if j.val = (Fin.last n).val + 1 then F (Fin.last n) j else 1) = 1 :=
    Finset.prod_eq_one fun j _ => if_neg (by have := j.2; simp only [Fin.val_last]; omega)
  rw [l, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg fun h => hj (Fin.ext (by simpa using h))
  · simp

theorem rts_eq_PP_dI (g : ArchimedeanGL₃ K (n + 1)) : simpleRootProduct g = PP (fun w => LocalHarmonicAnalysis.Lr.dI (g.1 w)) (fun w => LocalHarmonicAnalysis.Lr.dI (g.2 w)) := by
  unfold simpleRootProduct PP
  rw [prod_simple (fun i j => (∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j)) * ∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j)),
    Finset.prod_mul_distrib]
  congr 1 <;> exact Finset.prod_comm

theorem chain : ∀ {n : ℕ} (d : Fin (n + 1) → ℝ), (∀ i, 0 < d i) → ∀ i,
    d i / d (Fin.last n) ≤ ∏ j : Fin n, (1 + d j.castSucc / d j.succ) := by
  intro n
  induction n with
  | zero =>
    intro d hd i
    have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst this
    simp [div_self (hd _).ne']
  | succ n ih =>
    intro d hd i
    have hr := ih (fun j => d j.succ) (fun j => hd _)
    simp only [Fin.succ_last] at hr
    rw [Fin.prod_univ_succ]
    simp only [Fin.succ_castSucc] at hr
    have h0 := hr 0
    have hp : 0 < d (Fin.succ 0) / d (Fin.last (n + 1)) := div_pos (hd _) (hd _)
    have hR := hp.trans_le h0
    refine Fin.cases ?_ (fun i => ?_) i
    · have e : d 0 / d (Fin.last (n + 1)) = d 0 / d (Fin.succ 0) * (d (Fin.succ 0) / d (Fin.last (n + 1))) := by
        have a := (hd (Fin.succ 0)).ne'; have b := (hd (Fin.last (n + 1))).ne'
        field_simp
      rw [e]
      have q : 0 ≤ d 0 / d (Fin.succ 0) := (div_pos (hd _) (hd _)).le
      simp only [Fin.castSucc_zero]
      calc _ ≤ d 0 / d (Fin.succ 0) * _ := mul_le_mul_of_nonneg_left h0 q
        _ ≤ _ := by gcongr; linarith
    · have q : 0 ≤ d (Fin.castSucc 0) / d (Fin.succ 0) := (div_pos (hd _) (hd _)).le
      refine (hr i).trans ?_
      nlinarith

theorem le_prod {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) (a : ι) : f a ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  exact le_mul_of_one_le_right (by linarith [h a]) (one_le_finset_prod_real₂ _ _ h)

section PPs
variable {D₁ : RP K → Fin (n + 1) → ℝ} {D₂ : CP K → Fin (n + 1) → ℝ}

theorem one_le_row {d : Fin (n + 1) → ℝ} (hd : ∀ i, 0 < d i) : 1 ≤ ∏ i : Fin n, (1 + d i.castSucc / d i.succ) :=
  one_le_finset_prod_real₂ _ _ fun i => by have := div_pos (hd i.castSucc) (hd i.succ); linarith

theorem one_le_A (h₁ : ∀ w i, 0 < D₁ w i) : 1 ≤ ∏ w, ∏ i : Fin n, (1 + D₁ w i.castSucc / D₁ w i.succ) :=
  one_le_finset_prod_real₂ _ _ fun w => one_le_row (h₁ w)
theorem one_le_B (h₂ : ∀ w i, 0 < D₂ w i) : 1 ≤ ∏ w, ∏ i : Fin n, (1 + D₂ w i.castSucc / D₂ w i.succ) :=
  one_le_finset_prod_real₂ _ _ fun w => one_le_row (h₂ w)

theorem one_le_factorProduct (h₁ : ∀ w i, 0 < D₁ w i) (h₂ : ∀ w i, 0 < D₂ w i) : 1 ≤ PP D₁ D₂ :=
  one_le_mul_of_one_le_of_one_le (one_le_A h₁) (one_le_B h₂)

theorem div_last_le_PP_fst (h₁ : ∀ w i, 0 < D₁ w i) (h₂ : ∀ w i, 0 < D₂ w i) (w i) : D₁ w i / D₁ w (Fin.last n) ≤ PP D₁ D₂ :=
  (chain _ (h₁ w) i).trans ((le_prod (fun w => ∏ i : Fin n, (1 + D₁ w i.castSucc / D₁ w i.succ)) (fun w => one_le_row (h₁ w)) w).trans
    (le_mul_of_one_le_right (by linarith [one_le_A h₁]) (one_le_B h₂)))
theorem div_last_le_PP_snd (h₁ : ∀ w i, 0 < D₁ w i) (h₂ : ∀ w i, 0 < D₂ w i) (w i) : D₂ w i / D₂ w (Fin.last n) ≤ PP D₁ D₂ :=
  (chain _ (h₂ w) i).trans ((le_prod (fun w => ∏ i : Fin n, (1 + D₂ w i.castSucc / D₂ w i.succ)) (fun w => one_le_row (h₂ w)) w).trans
    (le_mul_of_one_le_left (by linarith [one_le_B h₂]) (one_le_A h₁)))
end PPs

section loc
variable {𝕜 : Type} [NormedField 𝕜]

theorem mat_le (M : Matrix (Fin m) (Fin m) 𝕜) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖M i j‖ ≤ B) : ‖M‖ ≤ m * B := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ (⟨m * B, by positivity⟩ : NNReal) := Finset.sup_le fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    simp only [NNReal.coe_sum, coe_nnnorm]
    calc ∑ j, ‖M i j‖ ≤ ∑ j : Fin m, B := Finset.sum_le_sum fun j _ => h i j
      _ = m * B := by simp
  exact NNReal.coe_le_coe.2 this

theorem diag_mul_ent {u : GL (Fin m) 𝕜} (hu : u.val.IsDiag) (i j) : u.val i i * (u⁻¹).val i j = (1 : Matrix (Fin m) (Fin m) 𝕜) i j := by
  have e : (u * u⁻¹).val i j = (1 : Matrix (Fin m) (Fin m) 𝕜) i j := by rw [mul_inv_cancel]; rfl
  rw [Units.val_mul] at e
  nth_rw 1 [← hu.diagonal_diag] at e
  rw [diagonal_mul] at e
  exact e

theorem diag_ne {u : GL (Fin m) 𝕜} (hu : u.val.IsDiag) (i) : u.val i i ≠ 0 := fun h => by
  have := diag_mul_ent hu i i
  simp [h] at this

theorem inv_ent {u : GL (Fin m) 𝕜} (hu : u.val.IsDiag) (i j) : (u⁻¹).val i j = if i = j then (u.val i i)⁻¹ else 0 := by
  have e := diag_mul_ent hu i j
  split_ifs with h
  · subst h
    rw [Matrix.one_apply_eq] at e
    exact eq_inv_of_mul_eq_one_right e
  · rw [Matrix.one_apply_ne h] at e
    exact (mul_eq_zero.1 e).resolve_left (diag_ne hu i)

theorem sc_ent (c : 𝕜ˣ) (u : GL (Fin m) 𝕜) (i j) : (GeneralLinearGroup.scalar (Fin m) c * u).val i j = c * u.val i j := by
  rw [Units.val_mul]
  show (Matrix.scalar (Fin m) (c : 𝕜) * u.val) i j = _
  simp [Matrix.scalar_apply, diagonal_mul]

theorem ent_sc (c : 𝕜ˣ) (u : GL (Fin m) 𝕜) (i j) : (u * GeneralLinearGroup.scalar (Fin m) c).val i j = u.val i j * c := by
  rw [Units.val_mul]
  show (u.val * Matrix.scalar (Fin m) (c : 𝕜)) i j = _
  simp [Matrix.scalar_apply, mul_diagonal]
end loc

theorem dI_eq_norm_diag_of_isDiag {𝕜 : Type} [RCLike 𝕜] {u : LocalHarmonicAnalysis.Lr.G 𝕜 m} (hu : u.val.IsDiag) (a) : LocalHarmonicAnalysis.Lr.dI u a = ‖u.val a a‖ := by
  have h : u.val.BlockTriangular id := fun i j hij => hu (ne_of_gt hij)
  have := dIm h (1 : LocalHarmonicAnalysis.Lr.G 𝕜 m) a
  rwa [mul_one, LocalHarmonicAnalysis.Lr.L.iwasawaDiag_one LocalHarmonicAnalysis.Lr.ext, mul_one] at this
end UnitaryWhittaker.WhittakerTranslateFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.WhittakerTranslateFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem norm_le_mul_of_entries_le (g : ArchimedeanGL₃ K m) {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ w i j, ‖(g.1 w).val i j‖ ≤ B) (h₂ : ∀ w i j, ‖(g.2 w).val i j‖ ≤ B) :
    ‖rI g‖ ≤ m * B := by
  have p : 0 ≤ (m : ℝ) * B := by positivity
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · exact (pi_norm_le_iff_of_nonneg p).2 fun w => mat_le _ hB (h₁ w)
  · exact (pi_norm_le_iff_of_nonneg p).2 fun w => mat_le _ hB (h₂ w)

theorem ent₀ (a : UnitaryConverseTheorem.GLAdeles K m) (i j) : ‖((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1‖ ≤ UnitaryConverseTheorem.nI a :=
  (norm_le_pi_norm (fun j => ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1) j).trans (norm_le_pi_norm (fun i j => ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1) i)

theorem ent₁ (g : ArchimedeanGL₃ K m) (w i j) : ‖(g.1 w).val i j‖ ≤ UnitaryConverseTheorem.nI (K := K) (g, 1) :=
  (norm_le_pi_norm (((LocalHarmonicAnalysis.FlathNumberField.jG ((g, 1) : UnitaryConverseTheorem.GLAdeles K m)).val i j).1).1 w).trans ((norm_fst_le _).trans (ent₀ _ i j))
theorem ent₂ (g : ArchimedeanGL₃ K m) (w i j) : ‖(g.2 w).val i j‖ ≤ UnitaryConverseTheorem.nI (K := K) (g, 1) :=
  (norm_le_pi_norm (((LocalHarmonicAnalysis.FlathNumberField.jG ((g, 1) : UnitaryConverseTheorem.GLAdeles K m)).val i j).1).2 w).trans ((norm_snd_le _).trans (ent₀ _ i j))

theorem ht_le_hI (g : ArchimedeanGL₃ K m) : ht g ≤ (1 + m) * UnitaryConverseTheorem.hI (K := K) (g, 1) := by
  have n0 : ∀ a : UnitaryConverseTheorem.GLAdeles K m, 0 ≤ UnitaryConverseTheorem.nI a := fun a => norm_nonneg _
  have a := norm_le_mul_of_entries_le g (n0 _) (ent₁ g) (ent₂ g)
  have b := norm_le_mul_of_entries_le g⁻¹ (n0 _) (ent₁ g⁻¹) (ent₂ g⁻¹)
  have e : ((g, 1) : UnitaryConverseTheorem.GLAdeles K m)⁻¹ = (g⁻¹, 1) := by simp
  have c := n0 ((g, 1) : UnitaryConverseTheorem.GLAdeles K m)
  have d := n0 ((g, 1) : UnitaryConverseTheorem.GLAdeles K m)⁻¹
  rw [← e] at b
  have hm : (0 : ℝ) ≤ m := by positivity
  unfold ht UnitaryConverseTheorem.hI
  nlinarith

section loc
variable {𝕜 : Type} [NormedField 𝕜]

theorem loc₁ {u : GL (Fin (n + 1)) 𝕜} (hu : u.val.IsDiag) {c : 𝕜ˣ} (hc : (c : 𝕜) = u.val (Fin.last n) (Fin.last n)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖u.val i i‖ / ‖u.val (Fin.last n) (Fin.last n)‖ ≤ B) (i j) : ‖(GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹ * u).val i j‖ ≤ B := by
  rw [sc_ent, norm_mul, Units.val_inv_eq_inv_val, hc, norm_inv]
  by_cases e : i = j
  · subst e
    rw [mul_comm, ← div_eq_mul_inv]
    exact h i
  · rw [hu e, norm_zero, mul_zero]
    exact hB

theorem loc₂ {u : GL (Fin (n + 1)) 𝕜} (hu : u.val.IsDiag) {c : 𝕜ˣ} (hc : (c : 𝕜) = u.val (Fin.last n) (Fin.last n)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖u.val (Fin.last n) (Fin.last n)‖ / ‖u.val i i‖ ≤ B) (i j) :
    ‖((GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹ * u)⁻¹).val i j‖ ≤ B := by
  rw [_root_.mul_inv_rev, ← map_inv, inv_inv, ent_sc, norm_mul, hc, inv_ent hu]
  split_ifs with e
  · subst e
    rw [norm_inv, mul_comm, ← div_eq_mul_inv]
    exact h i
  · rw [norm_zero, zero_mul]
    exact hB

theorem sc_tri (c : 𝕜ˣ) : (GeneralLinearGroup.scalar (Fin m) c).val.BlockTriangular id := fun i j hij => by
  show Matrix.scalar (Fin m) (c : 𝕜) i j = 0
  rw [Matrix.scalar_apply]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

theorem scalar_val_apply_diag (c : 𝕜ˣ) (a) : (GeneralLinearGroup.scalar (Fin m) c).val a a = c := by
  show Matrix.scalar (Fin m) (c : 𝕜) a a = _
  simp [Matrix.scalar_apply]
end loc

theorem rootGauge_scalar_mul (z : IdeleGroup₃ K) (g : ArchimedeanGL₃ K m) : simpleRootProduct ((scA (ι := Fin m) z).1 * g) = simpleRootProduct g := by
  have k₁ : ∀ w i j, LocalHarmonicAnalysis.Lr.dI (((scA (ι := Fin m) z).1 * g).1 w) i / LocalHarmonicAnalysis.Lr.dI (((scA (ι := Fin m) z).1 * g).1 w) j =
      LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j := fun w i j => by
    have e : ((scA (ι := Fin m) z).1 * g).1 w = GeneralLinearGroup.scalar (Fin m) (z.1.1 w) * g.1 w := rfl
    rw [e, dIm (sc_tri _), dIm (sc_tri _), scalar_val_apply_diag, scalar_val_apply_diag]
    exact mul_div_mul_left _ _ (norm_ne_zero_iff.2 (z.1.1 w).ne_zero)
  have k₂ : ∀ w i j, LocalHarmonicAnalysis.Lr.dI (((scA (ι := Fin m) z).1 * g).2 w) i / LocalHarmonicAnalysis.Lr.dI (((scA (ι := Fin m) z).1 * g).2 w) j =
      LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j := fun w i j => by
    have e : ((scA (ι := Fin m) z).1 * g).2 w = GeneralLinearGroup.scalar (Fin m) (z.1.2 w) * g.2 w := rfl
    rw [e, dIm (sc_tri _), dIm (sc_tri _), scalar_val_apply_diag, scalar_val_apply_diag]
    exact mul_div_mul_left _ _ (norm_ne_zero_iff.2 (z.1.2 w).ne_zero)
  simp only [simpleRootProduct, k₁, k₂]

section diag
variable {t : ArchimedeanGL₃ K (n + 1)}

def zt (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : IdeleGroup₃ K :=
  ((fun w => Units.mk0 _ (diag_ne (h.1 w) (Fin.last n)), fun w => Units.mk0 _ (diag_ne (h.2 w) (Fin.last n))), 1)

def tp (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : ArchimedeanGL₃ K (n + 1) := (scA (ι := Fin (n + 1)) (zt h)⁻¹).1 * t

theorem t_eq (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : (scA (ι := Fin (n + 1)) (zt h)).1 * tp h = t := by
  rw [tp, adelicScalar_inv, Prod.fst_inv, mul_inv_cancel_left]

def D₁ (t : ArchimedeanGL₃ K (n + 1)) (w : RP K) (i : Fin (n + 1)) : ℝ := ‖(t.1 w).val i i‖
def D₂ (t : ArchimedeanGL₃ K (n + 1)) (w : CP K) (i : Fin (n + 1)) : ℝ := ‖(t.2 w).val i i‖

theorem D₁_pos (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) (w i) : 0 < D₁ t w i := norm_pos_iff.2 (diag_ne (h.1 w) i)
theorem D₂_pos (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) (w i) : 0 < D₂ t w i := norm_pos_iff.2 (diag_ne (h.2 w) i)

def Pt (t : ArchimedeanGL₃ K (n + 1)) : ℝ := PP (D₁ t) (D₂ t)
def InverseFactorProduct (t : ArchimedeanGL₃ K (n + 1)) : ℝ := PP (fun w i => (D₁ t w i)⁻¹) (fun w i => (D₂ t w i)⁻¹)

theorem one_le_Pt (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : 1 ≤ Pt t := one_le_factorProduct (D₁_pos h) (D₂_pos h)
theorem one_le_inverseFactorProduct (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : 1 ≤ InverseFactorProduct t :=
  one_le_factorProduct (fun w i => inv_pos.2 (D₁_pos h w i)) (fun w i => inv_pos.2 (D₂_pos h w i))

theorem height_le_mul_inverseFactorProduct (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : ht (tp h) ≤ (1 + 2 * ((n + 1 : ℕ) : ℝ)) * (Pt t * InverseFactorProduct t) := by
  have hP := one_le_Pt h
  have hQ := one_le_inverseFactorProduct h
  have a : ‖rI (tp h)‖ ≤ ((n + 1 : ℕ) : ℝ) * Pt t := norm_le_mul_of_entries_le _ (zero_le_one.trans hP)
    (fun w i j => loc₁ (c := (zt h).1.1 w) (h.1 w) rfl (zero_le_one.trans hP) (fun i => div_last_le_PP_fst (D₁_pos h) (D₂_pos h) w i) i j)
    (fun w i j => loc₁ (c := (zt h).1.2 w) (h.2 w) rfl (zero_le_one.trans hP) (fun i => div_last_le_PP_snd (D₁_pos h) (D₂_pos h) w i) i j)
  have b : ‖rI (tp h)⁻¹‖ ≤ ((n + 1 : ℕ) : ℝ) * InverseFactorProduct t := norm_le_mul_of_entries_le _ (zero_le_one.trans hQ)
    (fun w i j => loc₂ (c := (zt h).1.1 w) (h.1 w) rfl (zero_le_one.trans hQ) (fun i => by
      have := div_last_le_PP_fst (D₁ := fun w i => (D₁ t w i)⁻¹) (D₂ := fun w i => (D₂ t w i)⁻¹) (fun w i => inv_pos.2 (D₁_pos h w i))
        (fun w i => inv_pos.2 (D₂_pos h w i)) w i
      simp only [inv_div_inv] at this
      exact this) i j)
    (fun w i j => loc₂ (c := (zt h).1.2 w) (h.2 w) rfl (zero_le_one.trans hQ) (fun i => by
      have := div_last_le_PP_snd (D₁ := fun w i => (D₁ t w i)⁻¹) (D₂ := fun w i => (D₂ t w i)⁻¹) (fun w i => inv_pos.2 (D₁_pos h w i))
        (fun w i => inv_pos.2 (D₂_pos h w i)) w i
      simp only [inv_div_inv] at this
      exact this) i j)
  have hm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  unfold ht
  nlinarith [mul_nonneg hm (mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ)), mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ),
    mul_nonneg hm (sub_nonneg.2 hP), mul_nonneg hm (sub_nonneg.2 hQ)]

theorem rootGauge_of_diagonal (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : simpleRootProduct t = Pt t := by
  rw [rts_eq_PP_dI]
  have e₁ : (fun w => LocalHarmonicAnalysis.Lr.dI (t.1 w)) = D₁ t := funext fun w => funext fun a => dI_eq_norm_diag_of_isDiag (h.1 w) a
  have e₂ : (fun w => LocalHarmonicAnalysis.Lr.dI (t.2 w)) = D₂ t := funext fun w => funext fun a => dI_eq_norm_diag_of_isDiag (h.2 w) a
  rw [e₁, e₂, Pt]

theorem rts_eI_mul_tp_eq_Pt (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : simpleRootProduct (eI K (n + 1) * tp h) = Pt t := by
  rw [rootGauge_triangularNormOne_mul isTriangularNormOneDiagonal_alternatingSign, tp, rootGauge_scalar_mul, rootGauge_of_diagonal h]

theorem prod_id {ι : Type} [Fintype ι] (a : ι → Fin n → ℝ) (ha : ∀ w i, 0 < a w i) (A M : ℕ) :
    (∏ w, ∏ i, a w i ^ A * (1 + a w i) ^ M) * (∏ w, ∏ i, (1 + (a w i)⁻¹)) ^ A = (∏ w, ∏ i, (1 + a w i)) ^ (A + M) := by
  simp only [← Finset.prod_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : a w i * (1 + (a w i)⁻¹) = 1 + a w i := by
    have := (ha w i).ne'
    field_simp
    ring
  calc a w i ^ A * (1 + a w i) ^ M * (1 + (a w i)⁻¹) ^ A = (a w i * (1 + (a w i)⁻¹)) ^ A * (1 + a w i) ^ M := by rw [mul_pow]; ring
    _ = _ := by rw [e, pow_add]

theorem gau_mul_Qt_pow_eq_Pt_pow (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) (A M : ℕ) : TotallyRealFunctoriality.gau A M t * InverseFactorProduct t ^ A = Pt t ^ (A + M) := by
  have p₁ : ∀ w i, 0 < D₁ t w (Fin.castSucc i) / D₁ t w (Fin.succ i) := fun w i => div_pos (D₁_pos h w _) (D₁_pos h w _)
  have p₂ : ∀ w i, 0 < D₂ t w (Fin.castSucc i) / D₂ t w (Fin.succ i) := fun w i => div_pos (D₂_pos h w _) (D₂_pos h w _)
  have a := prod_id _ p₁ A M
  have b := prod_id _ p₂ A M
  simp only [inv_div] at a b
  simp only [TotallyRealFunctoriality.gau, InverseFactorProduct, Pt, PP, norm_div, inv_div_inv]
  simp only [D₁, D₂] at a b ⊢
  rw [mul_pow, mul_pow, ← a, ← b]
  ring
end diag

theorem num {Y G P Q E T H C : ℝ} {r M : ℕ} (hY : 0 ≤ Y) (hG : 0 ≤ G) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hT0 : 0 ≤ T) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (h1 : Y * P ^ (2 * r + M) ≤ C * T ^ r * H) (hT : T ≤ E * (P * Q)) (hg : G * Q ^ r = P ^ (r + M)) : Y * G ≤ |C| * E ^ r * H := by
  have pP : 0 < P ^ (2 * r + M) := by positivity
  refine le_of_mul_le_mul_right ?_ pP
  have q : T ^ r ≤ (E * (P * Q)) ^ r := by gcongr
  calc Y * G * P ^ (2 * r + M) = (Y * P ^ (2 * r + M)) * G := by ring
    _ ≤ (C * T ^ r * H) * G := by gcongr
    _ ≤ (|C| * (E * (P * Q)) ^ r * H) * G := by
      have : C * T ^ r ≤ |C| * (E * (P * Q)) ^ r :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left q (abs_nonneg C))
      gcongr
    _ = |C| * E ^ r * H * P ^ r * (G * Q ^ r) := by rw [mul_pow, mul_pow]; ring
    _ = |C| * E ^ r * H * P ^ (2 * r + M) := by rw [hg]; ring
end UnitaryWhittaker.WhittakerTranslateFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.WhittakerTranslateFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem cen_comm (z : IdeleGroup₃ K) (y : ArchimedeanGL₃ K m) : (scA (ι := Fin m) z).1 * y = y * (scA (ι := Fin m) z).1 :=
  congrArg Prod.fst (adelicScalar_comm (ι := Fin m) z ((y, 1) : GA K (Fin m)))

theorem eI_mul_scalar_mul (z : IdeleGroup₃ K) (g x : ArchimedeanGL₃ K m) :
    eI K m * ((scA (ι := Fin m) z).1 * g) * x = (scA (ι := Fin m) z).1 * (eI K m * g * x) := by
  rw [← mul_assoc, ← cen_comm, mul_assoc, mul_assoc, mul_assoc]

theorem eI_mul_mul_eq_conj_mul_eI_mul (x u g : ArchimedeanGL₃ K m) : eI K m * (u * g) * x = (eI K m * u * (eI K m)⁻¹) * (eI K m * g * x) := by
  simp only [mul_assoc, inv_mul_cancel_left]

theorem bd_core {V : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {ω : Hecke K} (hV : FT V) (hω : UHe ω)
    (hc : ∀ (z : IdeleGroup₃ K) g, V 0 ((scA (ι := Fin (n + 1)) z).1 * g) = ω.χ (z.1, 1) * V 0 g) (x : ArchimedeanGL₃ K (n + 1)) :
    ∃ A : ℕ, ∀ M : ℕ, ∃ (C : ℝ) (B : ℕ), ∀ t g, TotallyRealFunctoriality.IsDiagonalAtInfinity t →
      ‖V 0 (eI K (n + 1) * (t * g) * x)‖ * TotallyRealFunctoriality.gau A M t ≤ C * UnitaryConverseTheorem.hI (K := K) (g, 1) ^ B := by
  obtain ⟨r, hr⟩ := hV.bd 1
  refine ⟨r, fun M => ?_⟩
  obtain ⟨C, B, hC⟩ := hr (2 * r + M)
  set E : ℝ := ht (eI K (n + 1)) * (1 + 2 * ((n + 1 : ℕ) : ℝ)) with hE
  have E0 : 0 ≤ E := mul_nonneg (ht_pos _).le (by positivity)
  refine ⟨|C| * E ^ r * ((1 + ((n + 1 : ℕ) : ℝ)) * ht x) ^ B, B, fun t g h => ?_⟩
  have e : eI K (n + 1) * (t * g) * x = (scA (ι := Fin (n + 1)) (zt h)).1 * (eI K (n + 1) * tp h * (g * x)) := by
    nth_rw 1 [← t_eq h]
    rw [mul_assoc _ (tp h) g, eI_mul_scalar_mul]
    simp only [mul_assoc]
  have nY : ‖V 0 (eI K (n + 1) * (t * g) * x)‖ = ‖V 0 (eI K (n + 1) * tp h * (g * x))‖ := by
    rw [e, hc, norm_mul, hω, one_mul]
  have b := hC 0 (by simp) (eI K (n + 1) * tp h) (g * x)
  rw [rts_eI_mul_tp_eq_Pt h] at b
  have hT : ht (eI K (n + 1) * tp h) ≤ E * (Pt t * InverseFactorProduct t) :=
    (ht_mul _ _).trans (by
      rw [hE, mul_assoc]
      exact mul_le_mul_of_nonneg_left (height_le_mul_inverseFactorProduct h) (ht_pos _).le)
  have gn : 0 ≤ TotallyRealFunctoriality.gau r M t := by
    have p : 0 < InverseFactorProduct t ^ r := pow_pos (zero_lt_one.trans_le (one_le_inverseFactorProduct h)) r
    have q : 0 < Pt t ^ (r + M) := pow_pos (zero_lt_one.trans_le (one_le_Pt h)) _
    have := gau_mul_Qt_pow_eq_Pt_pow h r M
    rw [← this] at q
    exact not_lt.1 fun hn => absurd q (not_lt.2 (mul_neg_of_neg_of_pos hn p).le)
  have core := num (norm_nonneg _) gn (one_le_Pt h) (one_le_inverseFactorProduct h) (ht_pos _).le E0 (pow_nonneg (ht_pos (g * x)).le B) b hT (gau_mul_Qt_pow_eq_Pt_pow h r M)
  rw [nY]
  refine core.trans ?_
  have hh : ht (g * x) ^ B ≤ ((1 + ((n + 1 : ℕ) : ℝ)) * ht x) ^ B * UnitaryConverseTheorem.hI (K := K) (g, 1) ^ B := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (ht_pos _).le ((ht_mul _ _).trans ?_) B
    have := ht_le_hI g
    have p := ht_pos x
    calc ht g * ht x ≤ (1 + ((n + 1 : ℕ) : ℝ)) * UnitaryConverseTheorem.hI (K := K) (g, 1) * ht x := by gcongr
      _ = _ := by ring
  calc |C| * E ^ r * ht (g * x) ^ B ≤ |C| * E ^ r * (((1 + ((n + 1 : ℕ) : ℝ)) * ht x) ^ B * UnitaryConverseTheorem.hI (K := K) (g, 1) ^ B) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring
end UnitaryWhittaker.WhittakerTranslateFamily
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer UnitaryWhittaker.WhittakerTranslateFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)

theorem whittakerRightTranslates_holds : WhittakerRightTranslates := by
  rintro K _ _ n V ω hV hω hc ⟨g₀, h₀⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨_, ⟨(eI K (n + 1))⁻¹ * g₀, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩ g
    exact ⟨g * x, funext fun y => by simp only [SymplecticTransfer.rt, mul_assoc]⟩
  · rintro _ ⟨x, rfl⟩
    exact (hV.cont 0).comp ((continuous_const.mul continuous_id).mul continuous_const)
  · rintro _ ⟨x, rfl⟩ u hu g
    show V 0 (eI K (n + 1) * (u * g) * x) = cb true u * V 0 (eI K (n + 1) * g * x)
    rw [eI_mul_mul_eq_conj_mul_eI_mul, hV.ne 0 _ (unipotent_conj_alternatingSign hu), cb_false_conj_eI_eq_cb_true hu]
  · rintro _ ⟨x, rfl⟩ z g
    show V 0 (eI K (n + 1) * ((scA (ι := Fin (n + 1)) z).1 * g) * x) = _ * V 0 (eI K (n + 1) * g * x)
    rw [eI_mul_scalar_mul, hc]
  · show V 0 (eI K (n + 1) * 1 * ((eI K (n + 1))⁻¹ * g₀)) ≠ 0
    simpa using h₀
  · rintro _ ⟨x, rfl⟩
    exact bd_core hV hω hc x
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem st0 (i : Fin m) : st (0 : Fin m → ℕ) i = i := by
  unfold st
  rw [dif_neg]
  rintro ⟨j, -, h⟩
  simp at h
theorem bp0 (c : Par K m) : bp (0 : RP K → Fin m → ℕ) c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st (0 : Fin m → ℕ) i) + off (0 : Fin m → ℕ) i = c.1 w i
  simp [st0, off]
theorem cn0 (c : Par K m) : cn (0 : RP K → Fin m → ℕ) c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st (0 : Fin m → ℕ) i) = c.1 w i
  rw [st0]

theorem differentiable_blockParameter {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : RP K → Fin m → ℕ) {L : E → Par K m} (hL : Differentiable ℂ L) : Differentiable ℂ fun τ => bp k (L τ) := by
  refine Differentiable.prodMk (differentiable_pi.2 fun w => differentiable_pi.2 fun i => ?_) (differentiable_snd.comp hL)
  refine Differentiable.add ?_ (differentiable_const _)
  have a : Differentiable ℂ fun τ => (L τ).1 := differentiable_fst.comp hL
  exact differentiable_pi.1 (differentiable_pi.1 a w) _

theorem continuous_cZ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (z : IdeleGroup₃ K) : Continuous fun μ : Par K m => cZ e l μ z := by
  unfold cZ cBI
  refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)
  · unfold AutomorphicRepresentationsGL.BadulescuRenardClassification.cB
    refine continuous_finsetProd _ fun a _ => Continuous.mul ?_ continuous_const
    have e1 : ((scA (ι := Fin m) z).1.1 w).val a a = (z.1.1 w : ℝ) := by simp [scA]
    rw [e1]
    unfold chR
    refine continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))
    simp
  · unfold AutomorphicRepresentationsGL.BadulescuRenardClassification.cB
    refine continuous_finsetProd _ fun a _ => Continuous.mul ?_ continuous_const
    have e1 : ((scA (ι := Fin m) z).1.2 w).val a a = (z.1.2 w : ℂ) := by simp [scA]
    rw [e1]
    unfold chC
    refine continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))
    simp

structure InverseLFactorBounds₂ (iL iL' : ℂ → Par K (n + 1) × Par K n → ℂ) : Prop where
  dp : ∀ s, Differentiable ℂ (iL s) ∧ Differentiable ℂ (iL' s)
  gr : ∀ R : ℝ, ∃ C : ℝ, ∀ s p, |s.re| ≤ R → ‖p‖ ≤ R → ‖iL s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s p‖ ≤ C * Real.exp (C * |s.im|)
  ds : ∀ p, Differentiable ℂ (iL · p) ∧ Differentiable ℂ (iL' · p)
  nz : ∀ p, ∀ s : ℂ, 1 + 2 * ‖p‖ ≤ |s.im| → iL s p ≠ 0 ∧ iL' s p ≠ 0

theorem exists_inverseLFactor_ne_zero {iL iL' : ℂ → Par K (n + 1) × Par K n → ℂ} (h : InverseLFactorBounds₂ iL iL') (p) : ∃ z, iL' z p ≠ 0 := by
  refine ⟨((1 + 2 * ‖p‖ : ℝ) : ℂ) * Complex.I, (h.nz p _ ?_).2⟩
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  exact le_abs_self _

theorem inverseLFactor_exp_growth_uniform {iL iL' : ℂ → Par K (n + 1) × Par K n → ℂ} (h : InverseLFactorBounds₂ iL iL') {P : ℂ → Par K (n + 1) × Par K n} (hP : Continuous P) (R₂ R' : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ∀ τ ∈ Metric.ball (0 : ℂ) R₂, ‖iL s (P τ)‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s (P τ)‖ ≤ C * Real.exp (C * |s.im|) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R₂).exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨C, hC⟩ := h.gr (max R' B)
  exact ⟨C, fun s hs τ hτ => hC s _ (hs.trans (le_max_left _ _))
    ((hB τ (Metric.ball_subset_closedBall hτ)).trans (le_max_right _ _))⟩

theorem inverseLFactor_exp_growth {iL iL' : ℂ → Par K (n + 1) × Par K n → ℂ} (h : InverseLFactorBounds₂ iL iL') (p) (R' : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ‖iL s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s p‖ ≤ C * Real.exp (C * |s.im|) := by
  obtain ⟨C, hC⟩ := h.gr (max R' ‖p‖)
  exact ⟨C, fun s hs => hC s _ (hs.trans (le_max_left _ _)) (le_max_right _ _)⟩

theorem norm_translate_mul_rootGauge_pow_le_gauge {c : Par K m} {w : ArchimedeanGL₃ K m → ℂ} (h : HasSharpGauge₃ c w) (x : ArchimedeanGL₃ K m) (N : ℕ) :
    ∃ C : ℝ, ∀ g, ‖w (eI K m * g * x)‖ * simpleRootProduct g ^ N ≤ C * phI c g := by
  obtain ⟨C, hC⟩ := h N x
  refine ⟨C, fun g => ?_⟩
  have := hC (eI K m * g)
  rwa [rootGauge_triangularNormOne_mul isTriangularNormOneDiagonal_alternatingSign, gauge_triangularNormOne_mul isTriangularNormOneDiagonal_alternatingSign] at this

theorem exists_norm_le_mul_gauge {c : Par K m} {w : ArchimedeanGL₃ K m → ℂ} (h : HasSharpGauge₃ c w) : ∃ C : ℝ, ∀ g, ‖w g‖ ≤ C * phI c g := by
  obtain ⟨C, hC⟩ := h 0 1
  refine ⟨C, fun g => ?_⟩
  have := hC g
  rwa [mul_one, pow_zero, mul_one] at this

theorem ps_scale {F F' : ArchimedeanGL₃ K (n + 1) → ℂ} {f : ArchimedeanGL₃ K n → ℂ} {c : ℂ} (h : ∀ g, F g = c * F' g) (νs : Measure (ArchimedeanGL₃ K n)) (s : ℂ) :
    PsI νs F f s = c * PsI νs F' f s ∧ DualZetaIntegral₃ νs F f s = c * DualZetaIntegral₃ νs F' f s := by
  constructor
  · simp only [PsI]
    rw [← integral_const_mul]
    congr 1; funext g; rw [h]; ring
  · simp only [DualZetaIntegral₃, PsI]
    rw [← integral_const_mul]
    congr 1; funext g
    simp only [tilde_apply_eq₂]
    rw [h]; ring

theorem strip_zero_one_of_abs_re_lt_quarter {c : Par K (n + 1)} {c' : Par K n}
    (small : ∀ i j, (∀ w, |(c.1 w i + c'.1 w j).re| < 1 / 4) ∧ ∀ w, |(c.2 w i + c'.2 w j).re| < 1 / 4) {s : ℂ}
    (h1 : 1 / 4 < s.re) (h2 : s.re < 1 - 1 / 4) : Str 0 1 s c c' := by
  have key : ∀ t : ℂ, |t.re| < 1 / 4 → (0 : EReal) < ((s.re + t.re : ℝ) : EReal) ∧ (((s.re + t.re : ℝ) : EReal) < 1) := fun t ht => by
    have := abs_lt.1 ht
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < s.re + t.re), by exact_mod_cast (by linarith : s.re + t.re < (1 : ℝ))⟩
  refine fun i j => ⟨fun w => ?_, fun w => ?_⟩
  · have := key _ ((small i j).1 w)
    simpa [add_assoc] using this
  · have := key _ ((small i j).2 w)
    simpa [add_assoc] using this

theorem local1 (hFE : FEs) (tr : SmoothingRightTranslation) {νs : Measure (ArchimedeanGL₃ K n)} (hν : IsSec νs) (c1 : C1 νs) (c3 : C3 K) (hn : 0 < n)
    {lN : Measure (ArchUnipotent K (n + 1))} {lN' : Measure (ArchUnipotent K n)} {ν : Measure (ArchimedeanGL₃ K (n + 1))} {ν' : Measure (ArchimedeanGL₃ K n)}
    (hlN : lN.IsHaarMeasure) (hlN' : lN'.IsHaarMeasure) (hνh : ν.IsHaarMeasure) (hνh' : ν'.IsHaarMeasure)
    {e l e' l'} {μ : Par K (n + 1)} {μ' : Par K n} {w : ArchimedeanGL₃ K (n + 1) → ℂ} {w' : ArchimedeanGL₃ K n → ℂ} (x : ArchimedeanGL₃ K (n + 1))
    (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ)) (hμ' : μ' ∈ BlockParameterCone₂ (0 : RP K → Fin n → ℕ))
    (j : ∃ a f, (glL (RP K) (CP K) (n + 1)).Test a ∧ Sect e l μ f ∧ w = Jac lN (RightConvolution₃ ν (fun y => a (rI y)) f) ∧ HasSharpGauge₃ μ w)
    (j' : ∃ a f, (glL (RP K) (CP K) n).Test a ∧ Sect e' l' μ' f ∧ w' = Jac lN' (RightConvolution₃ ν' (fun y => a (rI y)) f) ∧ HasSharpGauge₃ μ' w')
    (wc : Continuous w) (wc' : Continuous w')
    (sm : ∀ i j, (∀ v, |(μ.1 v i + μ'.1 v j).re| < 1 / 4) ∧ ∀ v, |(μ.2 v i + μ'.2 v j).re| < 1 / 4)
    {aa bb : ℂ → ℂ} (as : Differentiable ℂ aa) (bs : Differentiable ℂ bb) {z : ℂ} (bz : bb z ≠ 0)
    (hT : MeromorphicEq (fun s => aa s / bb s) (TateGammaProduct e l μ e' l' μ'))
    (gr : ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ‖aa s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s‖ ≤ C * Real.exp (C * |s.im|)) :
    ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => w (eI K (n + 1) * g * x)) w' s * aa s)
      (fun s => DualZetaIntegral₃ νs (fun g => w (eI K (n + 1) * g * x)) w' (1 - s) * bb s) G := by
  obtain ⟨a, f, ta, sf, hw, sg⟩ := j
  obtain ⟨a', f', ta', sf', hw', sg'⟩ := j'
  obtain ⟨a₁, ta₁, h₁⟩ := tr K (n + 1) lN ν a x hνh ta
  have eF : (fun g => w (eI K (n + 1) * g * x)) = fun g => Jac lN (RightConvolution₃ ν (fun y => a₁ (rI y)) f) (eI K (n + 1) * g) :=
    funext fun g => by rw [hw]; exact h₁ f _
  have Fc : Continuous fun g => w (eI K (n + 1) * g * x) := wc.comp ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨hZ, hZd⟩ := sharp c1 c3 Fc wc' (norm_translate_mul_rootGauge_pow_le_gauge sg x) (exists_norm_le_mul_gauge sg') sm
  refine glue (by norm_num) le_rfl hZ.1 hZd.1 hZ.2 hZd.2 as bs gr (rel_id hZ hZd as bs bz hT fun s h1 h2 => ?_)
  rw [eF, hw']
  exact hFE K n lN lN' ν ν' νs e l μ e' l' μ' a₁ f a' f' s hn hlN hlN' hνh hνh' hν hμ hμ' ta₁ ta' sf sf' (strip_zero_one_of_abs_re_lt_quarter sm h1 h2)
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem abs_re_add_lt_quarter {c : Par K (n + 1)} {c' : Par K n} (h1 : ∀ i, (∀ v, |(c.1 v i).re| < 1 / 8) ∧ ∀ v, |(c.2 v i).re| < 1 / 8)
    (h2 : ∀ i, (∀ v, |(c'.1 v i).re| < 1 / 8) ∧ ∀ v, |(c'.2 v i).re| < 1 / 8) :
    ∀ i j, (∀ v, |(c.1 v i + c'.1 v j).re| < 1 / 4) ∧ ∀ v, |(c.2 v i + c'.2 v j).re| < 1 / 4 := fun i j => by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have a := abs_lt.1 ((h1 i).1 v); have b := abs_lt.1 ((h2 j).1 v)
    rw [Complex.add_re]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have a := abs_lt.1 ((h1 i).2 v); have b := abs_lt.1 ((h2 j).2 v)
    rw [Complex.add_re]; exact abs_lt.2 ⟨by linarith, by linarith⟩

def LocalFunctionalEquationLocus (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (w : Par K m → ArchimedeanGL₃ K m → ℂ) (V : Set (Par K m)) : Prop :=
  ∀ μ ∈ V, μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) ∧ (∃ a f, (glL (RP K) (CP K) m).Test a ∧ Sect e l μ f ∧ w μ = Jac lN (RightConvolution₃ ν (fun y => a (rI y)) f) ∧ HasSharpGauge₃ μ (w μ)) ∧
    ∀ i, (∀ v, |(μ.1 v i).re| < 1 / 8) ∧ ∀ v, |(μ.2 v i).re| < 1 / 8

theorem core (hFE : FEs) (hL : Link) (tr : SmoothingRightTranslation) {νs : Measure (ArchimedeanGL₃ K n)} (hν : IsSec νs) (c1 : C1 νs) (c2 : C2 νs) (c3 : C3 K) (hn : 0 < n)
    {lN : Measure (ArchUnipotent K (n + 1))} {lN' : Measure (ArchUnipotent K n)} {ν : Measure (ArchimedeanGL₃ K (n + 1))} {ν' : Measure (ArchimedeanGL₃ K n)}
    (hlN : lN.IsHaarMeasure) (hlN' : lN'.IsHaarMeasure) (hνh : ν.IsHaarMeasure) (hνh' : ν'.IsHaarMeasure)
    {e l e' l' k k'} {W : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {w : Par K n → ArchimedeanGL₃ K n → ℂ} (hW : EntireWhittakerFamily₂ lN ν e l k W) (hw : EntireWhittakerFamily₂ lN' ν' e' l' k' w)
    {i0 i0' : ℂ → Par K (n + 1) × Par K n → ℂ} (h0 : InverseLFactorBounds₂ i0 i0')
    (E0 : ∀ p, MeromorphicEq (fun s => i0 s p / i0' s p) (TateGammaProduct e l (bp (0 : RP K → Fin (n + 1) → ℕ) p.1) e' l' (bp (0 : RP K → Fin n → ℕ) p.2)))
    {V₀ : Set (Par K (n + 1))} {V₀' : Set (Par K n)} (o₀ : IsOpen V₀) (o₀' : IsOpen V₀')
    (J : LocalFunctionalEquationLocus lN ν e l W V₀) (J' : LocalFunctionalEquationLocus lN' ν' e' l' w V₀') (x : ArchimedeanGL₃ K (n + 1))
    {L : ℂ → Par K (n + 1)} {L' : ℂ → Par K n} (hLd : Differentiable ℂ L) (hLd' : Differentiable ℂ L') (hL0 : L 0 ∈ V₀) (hL0' : L' 0 ∈ V₀')
    {q : Par K (n + 1)} {q' : Par K n} (hq : L 1 = q) (hq' : L' 1 = q') {c : Par K (n + 1)} {c' : Par K n} (sg : HasSharpGauge₃ c (W q)) (sg' : HasSharpGauge₃ c' (w q'))
    (sm : ∀ i j, (∀ v, |(c.1 v i + c'.1 v j).re| < 1 / 4) ∧ ∀ v, |(c.2 v i + c'.2 v j).re| < 1 / 4)
    {a2 b2 : ℂ → ℂ} (ha2 : Differentiable ℂ a2) (hb2 : Differentiable ℂ b2) {z2 : ℂ} (bz2 : b2 z2 ≠ 0)
    (hT : MeromorphicEq (fun s => a2 s / b2 s) (TateGammaProduct e l q e' l' q'))
    (gr2 : ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ‖a2 s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖b2 s‖ ≤ C * Real.exp (C * |s.im|)) :
    ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => W q (eI K (n + 1) * g * x)) (w q') s * a2 s)
      (fun s => DualZetaIntegral₃ νs (fun g => W q (eI K (n + 1) * g * x)) (w q') (1 - s) * b2 s) G := by
  subst hq; subst hq'
  have hP : Differentiable ℂ fun τ => (L τ, L' τ) := hLd.prodMk hLd'
  have oV : IsOpen ((L ⁻¹' V₀ ∩ L' ⁻¹' V₀') ∩ Metric.ball 0 2) :=
    ((o₀.preimage hLd.continuous).inter (o₀'.preimage hLd'.continuous)).inter Metric.isOpen_ball
  have wc : ∀ μ, Continuous (W μ) := fun μ => hW.cont.comp (continuous_const.prodMk continuous_id)
  have wc' : ∀ μ, Continuous (w μ) := fun μ => hw.cont.comp (continuous_const.prodMk continuous_id)
  have Fc : Continuous fun g => W (L 1) (eI K (n + 1) * g * x) := (wc _).comp ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨hZ, hZd⟩ := sharp c1 c3 Fc (wc' _) (norm_translate_mul_rootGauge_pow_le_gauge sg x) (exists_norm_le_mul_gauge sg') sm
  obtain ⟨z0, bz0⟩ := exists_inverseLFactor_ne_zero h0 (L 1, L' 1)
  have E1 := E0 (L 1, L' 1)
  simp only [bp0] at E1
  refine block_step hL c2 c3 (ft_comp_differentiable_parameter hW hLd) (ft_comp_differentiable_parameter hw hLd') x (aa := fun s τ => i0 s (L τ, L' τ)) (bb := fun s τ => i0' s (L τ, L' τ))
    oV ⟨0, ⟨hL0, hL0'⟩, by simp⟩ inter_subset_right (fun τ => (h0.ds _).1) (fun τ => (h0.ds _).2) (fun s => (h0.dp s).1.comp hP)
    (fun s => (h0.dp s).2.comp hP) (inverseLFactor_exp_growth_uniform h0 hP.continuous 2) ?_ hZ hZd ha2 hb2
    (cross (h0.ds _).1 (h0.ds _).2 ha2 hb2 bz0 bz2 E1 hT) bz0 gr2
  intro τ hτ
  obtain ⟨b1, j1, s1⟩ := J _ hτ.1.1
  obtain ⟨b2', j2, s2⟩ := J' _ hτ.1.2
  have E2 := E0 (L τ, L' τ)
  simp only [bp0] at E2
  obtain ⟨z, bz⟩ := exists_inverseLFactor_ne_zero h0 (L τ, L' τ)
  exact local1 hFE tr hν c1 c3 hn hlN hlN' hνh hνh' x b1 b2' j1 j2 (wc _) (wc' _) (abs_re_add_lt_quarter s1 s2) (h0.ds _).1 (h0.ds _).2 bz E2 (inverseLFactor_exp_growth h0 _)

theorem fin_step (hL : Link) {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) (c3 : C3 K) {Wv : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {wl : ℂ → ArchimedeanGL₃ K n → ℂ}
    (hV : FT Wv) (hw : FT wl) (x : ArchimedeanGL₃ K (n + 1)) {aa bb : ℂ → ℂ → ℂ} {Vf : Set ℂ} (oV : IsOpen Vf) (ne : Vf.Nonempty)
    (sub : Vf ⊆ Metric.ball 0 2) (as : ∀ τ, Differentiable ℂ (aa · τ)) (bs : ∀ τ, Differentiable ℂ (bb · τ))
    (at' : ∀ s, Differentiable ℂ (aa s)) (bt : ∀ s, Differentiable ℂ (bb s))
    (gr : ∀ R' : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ∀ τ ∈ Metric.ball (0 : ℂ) 2, ‖aa s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s τ‖ ≤ C * Real.exp (C * |s.im|))
    (hG : ∀ τ ∈ Vf, ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => Wv τ (eI K (n + 1) * g * x)) (wl τ) s * aa s τ)
      (fun s => DualZetaIntegral₃ νs (fun g => Wv τ (eI K (n + 1) * g * x)) (wl τ) (1 - s) * bb s τ) G) {α T : ℝ}
    (an : ∀ s : ℂ, α < s.re → aa s 0 ≠ 0) (bn : ∀ s : ℂ, s.re < 1 - α → bb s 0 ≠ 0)
    (ia : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s 0)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (ib : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(bb s 0)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (pa : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s 0 / aa s 0‖ ≤ C * |s.im| ^ N)
    (pb : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖aa s 0 / bb s 0‖ ≤ C * |s.im| ^ N) :
    ∃ M Md, TotallyRealFunctoriality.Cont νs α (fun g => Wv 0 (eI K (n + 1) * g * x)) (wl 0) M ∧
      TotallyRealFunctoriality.Cont νs α (TotallyRealFunctoriality.dualWhittakerArchimedean fun g => Wv 0 (eI K (n + 1) * g * x)) (fun h => TotallyRealFunctoriality.dualWhittakerArchimedean (wl 0) (TotallyRealFunctoriality.sgI K n * h)) Md ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = aa s 0 / bb s 0 * M s := by
  obtain ⟨r, hr⟩ := lp_of hV hw x 2
  obtain ⟨x₁, -, dP, dQ, H⟩ := lp_link hL c2 c3 hr oV ne sub as bs at' bt gr hG
  have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  obtain ⟨G, hG0⟩ := H 0 m0
  exact arch_final hG0 (dom_at dP m0) (dom_at dQ m0) (measurable_zetaIntegrand₂ hr 0) (measurable_dualZetaIntegrand c3 hr 0) (as 0) (bs 0) an bn ia ib pa pb
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
