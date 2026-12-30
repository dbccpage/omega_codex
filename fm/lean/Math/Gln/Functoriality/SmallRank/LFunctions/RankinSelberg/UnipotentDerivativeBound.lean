import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc unipotentOfMatrix_add unipotentOfMatrix_zero map_unipotentOfMatrix uX_val_eq_self_of_rad rad_wc_uX_val continuous_unipotentOfMatrix)
open RankinSelbergTheory.A1 (localChart_matrixRealisation matrixRealisation_inv_mul Sm.at norm_aff isOpen_range_rI)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def Mkl (b : Fin m) : ArchimedeanMatrix K m →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m where
  toFun w := (fun v => Matrix.of fun a c => if wc b c < wc b a then (w a c).1 v else 0,
    fun v => Matrix.of fun a c => if wc b c < wc b a then (w a c).2 v else 0)
  map_add' w w' := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> ext a c <;>
      simp only [Matrix.of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply] <;> split_ifs <;> simp
  map_smul' r w := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> ext a c <;>
      simp only [Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
        Matrix.add_apply] <;> split_ifs <;> simp
def ColumnMatrixEmbedding (b : Fin m) : ArchimedeanMatrix K m →L[ℝ] ArchimedeanMatrixAlgebra₂ K m := LinearMap.toContinuousLinearMap (Mkl b)

theorem uB_inc_snd_eq_one (b : Fin m) (w : ArchimedeanMatrix K m) : (uB b (inc w)).2 = 1 := by
  show Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (uX b (inc w)) = 1
  rw [map_unipotentOfMatrix, show (inc w).map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) = 0 from by funext a c; simp [inc]]; exact unipotentOfMatrix_zero

theorem rI_uB_eq_one_add (b : Fin m) (w : ArchimedeanMatrix K m) : rI (uB b (inc w)).1 = 1 + ColumnMatrixEmbedding b w := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show ((Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR v) (uX b (inc w)) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = _
    rw [map_unipotentOfMatrix, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val]; ext a c
    simp [ColumnMatrixEmbedding, Mkl, LocalHarmonicAnalysis.CuspFormDecay.mk_apply, inc, LocalHarmonicAnalysis.FlathNumberField.eR]
  · show ((Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC v) (uX b (inc w)) : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = _
    rw [map_unipotentOfMatrix, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val]; ext a c
    simp [ColumnMatrixEmbedding, Mkl, LocalHarmonicAnalysis.CuspFormDecay.mk_apply, inc, LocalHarmonicAnalysis.FlathNumberField.eC]

theorem conj_unipotent_archimedean (b : Fin m) (g : G K m) (w : ArchimedeanMatrix K m) :
    g⁻¹ * uB b (inc w) * g = ((g.1⁻¹ * (uB b (inc w)).1 * g.1, 1) : G K m) :=
  Prod.ext rfl (by show g.2⁻¹ * (uB b (inc w)).2 * g.2 = 1; rw [uB_inc_snd_eq_one, mul_one, inv_mul_cancel])

theorem rI_conj_uB (b : Fin m) (g : G K m) (w : ArchimedeanMatrix K m) :
    rI (g.1⁻¹ * (uB b (inc w)).1 * g.1) = 1 + rI g.1⁻¹ * ColumnMatrixEmbedding b w * rI g.1 := by
  rw [map_mul, map_mul, rI_uB_eq_one_add, mul_add, add_mul, mul_one, matrixRealisation_inv_mul]

def Aop (b : Fin m) (N : ℕ) (g : G K m) :=
  ((ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K m) (rI g.1⁻¹) (rI g.1)).comp (ColumnMatrixEmbedding b)).comp (LL K m N)
theorem Aop_apply (b : Fin m) (N : ℕ) (g : G K m) (s) : Aop b N g s = rI g.1⁻¹ * ColumnMatrixEmbedding b (LL K m N s) * rI g.1 := rfl

theorem f_eq (φ : G K m → ℂ) (b : Fin m) (N : ℕ) (g : G K m) (s0 s : Fin (rk K m) → ℝ) :
    φ (uB b (inc (LL K m N s)) * g) =
      lc φ (uB b (inc (LL K m N s0)) * g) (Aop b N g s + (1 - Aop b N g s0)) := by
  have e : Aop b N g s + (1 - Aop b N g s0) = rI (g.1⁻¹ * (uB b (inc (LL K m N (s - s0)))).1 * g.1) := by
    rw [rI_conj_uB, ← Aop_apply, map_sub]; abel
  rw [e, localChart_matrixRealisation, ← conj_unipotent_archimedean, ← mul_assoc, ← mul_assoc, mul_assoc _ g, mul_inv_cancel, mul_one, ← uB_map_add, ← inc_add,
    ← map_add, add_sub_cancel]

theorem inc_zero : inc (0 : ArchimedeanMatrix K m) = 0 := by funext a c; rfl
theorem uB_zero_eq_one (b : Fin m) : uB b (0 : AdelicMatrix₃ K m) = 1 := by
  rw [uB, unipotentOfMatrix_zero]; exact LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_one])

theorem bd_g0 {φ : G K m → ℂ} (hφ : Cu φ) (hs : Sm φ) {U : Subgroup (GF K m)} (hU : Fix U φ) {j k : ℕ} (hjk : j ≤ k)
    {B : ℝ} (hB : RightDerivativesBounded₂ k B φ) (b : Fin m) (hb : ∃ c, b < c) {N : ℕ} (hN : 0 < N) (g : G K m)
    (hg : ∀ y, EntriesDivisibleBy N y → g.2⁻¹ * uX b y * g.2 ∈ U) :
    ‖φ g‖ ≤ (2 * rk K m) ^ j * (B * ‖Aop b N g‖ ^ j) := by
  have hB0 : ∀ g, ‖φ g‖ ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.norm hB
  set f : (Fin (rk K m) → ℝ) → ℂ := fun s => φ (uB b (inc (LL K m N s)) * g) with hf
  have f0 : f 0 = φ g := by simp only [hf, map_zero, inc_zero, uB_zero_eq_one, one_mul]
  have hrat : ∀ q z, φ (uB b (rationalAdelicMatrix q + z) * g) = φ (uB b z * g) := fun q z => by
    rw [uB_map_add, uB_ratM, mul_assoc, hφ.inv]
  have hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, φ (uB b (z + finiteMatrixInclusion y) * g) = φ (uB b z * g) := fun y hy z => by
    rw [uB_map_add, uB_finiteMatrixInclusion]
    have : (((1 : ArchimedeanGL₃ K m), uX b y) : G K m) * g = g * (((1 : ArchimedeanGL₃ K m), g.2⁻¹ * uX b y * g.2) : G K m) :=
      Prod.ext (by simp) (by simp [mul_assoc])
    rw [mul_assoc, this, ← mul_assoc, hU _ (hg y hy)]
  have hper : Per f := periodic_comp_latticeMap (F := fun z => φ (uB b z * g)) hrat hfin
  have hmean : ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, f s = 0 := mean_phi hφ hU hB0 b hb hN g hg
  have loc : ∀ s0, f = fun s => lc φ (uB b (inc (LL K m N s0)) * g) (Aop b N g s + (1 - Aop b N g s0)) :=
    fun s0 => funext fun s => f_eq φ b N g s0 s
  have one : ∀ s0, Aop b N g s0 + (1 - Aop b N g s0) = 1 := fun s0 => add_sub_cancel _ _
  have hcd : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun s0 => by
    have h1 := Sm.at hs (uB b (inc (LL K m N s0)) * g) 1
    rw [map_one] at h1
    rw [loc s0]
    have h2 : ContDiffAt ℝ ∞ (lc φ (uB b (inc (LL K m N s0)) * g)) (Aop b N g s0 + (1 - Aop b N g s0)) := by
      rw [one s0]; exact h1
    exact ContDiffAt.comp (f := fun s => Aop b N g s + (1 - Aop b N g s0)) s0 h2
      ((Aop b N g).contDiff.add contDiff_const).contDiffAt
  have hder : ∀ s0, ‖iteratedFDeriv ℝ j f s0‖ ≤ B * ‖Aop b N g‖ ^ j := fun s0 => by
    rw [loc s0]
    refine (norm_aff isOpen_range_rI (hs _) (Aop b N g) (1 - Aop b N g s0) (by rw [one s0]; exact ⟨1, map_one _⟩) j).trans ?_
    rw [one s0]
    exact mul_le_mul_of_nonneg_right (hB j hjk _) (by positivity)
  have := per_bd j f hcd hper hmean _ hder 0
  rwa [f0] at this

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter Topology Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG aT matL d1 aT_conj e_norm d1_conj)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc unipotentOfMatrix_add unipotentOfMatrix_zero map_unipotentOfMatrix uX_val_eq_self_of_rad rad_wc_uX_val continuous_unipotentOfMatrix wc_lt_wc_iff)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
section gen
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R] [FiniteDimensional ℝ R] [Nontrivial R]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem contractG {τ : ι → ℝ} {wt : ι → ℤ} {Y : GL ι (R × B)} (hY : SymplecticTransfer.Rad wt Y.val) {s : ℝ}
    (hs : ∀ x y, wt y < wt x → s ≤ τ x - τ y) : d1 ((aT τ)⁻¹ * Y * aT τ) ≤ Real.exp (-s) * d1 Y := by
  have p : 0 ≤ Real.exp (-s) * d1 Y := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg p).2 fun x => (pi_norm_le_iff_of_nonneg p).2 fun y => ?_
  show ‖(((aT τ)⁻¹ * Y * aT τ).val x y).1 - ((1 : Matrix ι ι (R × B)) x y).1‖ ≤ _
  rw [aT_conj]
  by_cases hxy : wt y < wt x
  · have hne : x ≠ y := fun e => by simp [e] at hxy
    rw [one_apply_ne hne, Prod.fst_zero, sub_zero, e_norm]
    have : ‖(Y.val x y).1‖ ≤ d1 Y := by
      have h := (norm_le_pi_norm ((matL Y - matL (1 : GL ι (R × B))) x) y).trans
        (norm_le_pi_norm (matL Y - matL (1 : GL ι (R × B))) x)
      simp only [matL, Pi.sub_apply, Units.val_one, one_apply_ne hne, Prod.fst_zero, sub_zero] at h; exact h
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hs x y hxy])) this (norm_nonneg _) (Real.exp_pos _).le
  · rw [hY x y (not_lt.1 hxy), one_apply]
    split_ifs with e
    · subst e; simpa [LocalHarmonicAnalysis.FlathNumberField.e_zero] using p
    · simpa using p
end gen

theorem firstDerivative_unipotent (b : Fin m) (w : Fin m → Fin m → ArchimedeanCompletionProduct K) : d1 (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (uX b (inc w)) ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  show ‖((uX b (inc w)).val a c).1 - ((1 : Matrix (Fin m) (Fin m) (AdeleRingProduct K)) a c).1‖ ≤ _
  rw [LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val, Matrix.add_apply, Prod.fst_add, add_sub_cancel_left, LocalHarmonicAnalysis.CuspFormDecay.mk_apply]
  split_ifs
  · exact (norm_le_pi_norm (w a) c).trans (norm_le_pi_norm w a)
  · simp

theorem d1_nn (Y : GL (Fin m) (AdeleRingProduct K)) : 0 ≤ d1 (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) Y := norm_nonneg _

theorem conj_le {c g : GL (Fin m) (AdeleRingProduct K)} {Rc D : ℝ} (hc0 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) c‖ ≤ Rc)
    (hc1 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) c⁻¹‖ ≤ Rc) (hg : d1 (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) g ≤ D) :
    d1 (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (c⁻¹ * g * c) ≤ m * (m * (Rc * D) * Rc) := by
  have R0 : 0 ≤ Rc := (norm_nonneg _).trans hc0
  have D0 : 0 ≤ D := (d1_nn g).trans hg
  have n0 : (0 : ℝ) ≤ m := by positivity
  refine (d1_conj c g).trans ?_
  simp only [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hc1 hg (d1_nn g) R0) n0) hc0
    (norm_nonneg _) (by positivity)) n0

theorem d1_chain (b : Fin m) {R0 R1 : ℝ} {u y : GL (Fin m) (AdeleRingProduct K)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u)
    (hu0 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) u‖ ≤ R0) (hu1 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) u⁻¹‖ ≤ R0)
    (hy0 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) y‖ ≤ R1) (hy1 : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) y⁻¹‖ ≤ R1)
    (t : Fin m → ℝ) {s : ℝ} (hs : ∀ x z : Fin m, x ≤ b → b < z → s ≤ t x - t z) (w : Fin m → Fin m → ArchimedeanCompletionProduct K) :
    d1 (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) ((u * aT t * y)⁻¹ * uX b (inc w) * (u * aT t * y)) ≤
      m * (m * (R1 * (Real.exp (-s) * (m * (m * (R0 * ‖w‖) * R0)))) * R1) := by
  have e : (u * aT t * y)⁻¹ * uX b (inc w) * (u * aT t * y) =
      y⁻¹ * ((aT (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) t)⁻¹ * (u⁻¹ * uX b (inc w) * u) * aT t) * y := by group
  rw [e]
  refine conj_le hy0 hy1 ((contractG (LocalHarmonicAnalysis.FlathNumberField.conj_U hu (rad_wc_uX_val _)) fun x z h => hs x z (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
    (mul_le_mul_of_nonneg_left (conj_le hu0 hu1 (firstDerivative_unipotent b w)) (Real.exp_pos _).le))

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG aT matL d1)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem lin_le {𝕜 : Type} [NormedField 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖A i j‖ ≤ C) : ‖A‖ ≤ m * C := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (m * C).toNNReal := Finset.sup_le fun i _ => by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j, (‖A i j‖₊ : ℝ) ≤ ∑ _j : Fin m, C := Finset.sum_le_sum fun j _ => h i j
      _ = m * C := by simp
  exact (NNReal.coe_le_coe.2 this).trans (by rw [Real.coe_toNNReal _ (by positivity)])

def Tr (M : Fin m → Fin m → ArchimedeanCompletionProduct K) : ArchimedeanMatrixAlgebra₂ K m :=
  (fun v => Matrix.of fun a c => (M a c).1 v, fun v => Matrix.of fun a c => (M a c).2 v)
theorem Tr_sub (M M' : Fin m → Fin m → ArchimedeanCompletionProduct K) : Tr (M - M') = Tr M - Tr M' := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> ext a c <;> simp [Tr]
theorem Tr_one : Tr (matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (1 : GL (Fin m) (AdeleRingProduct K))) = 1 := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> ext a c <;>
    simp [Tr, matL, Matrix.one_apply] <;> split_ifs <;> simp
theorem Tr_le (M : Fin m → Fin m → ArchimedeanCompletionProduct K) : ‖Tr M‖ ≤ m * ‖M‖ := by
  have h0 : 0 ≤ (m : ℝ) * ‖M‖ := by positivity
  have e : ∀ a c, ‖M a c‖ ≤ ‖M‖ := fun a c => (norm_le_pi_norm (M a) c).trans (norm_le_pi_norm M a)
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h0).2 fun v => ?_, (pi_norm_le_iff_of_nonneg h0).2 fun v => ?_⟩
  · exact lin_le _ (norm_nonneg _) fun a c => (norm_le_pi_norm _ v).trans ((norm_fst_le _).trans (e a c))
  · exact lin_le _ (norm_nonneg _) fun a c => (norm_le_pi_norm _ v).trans ((norm_snd_le _).trans (e a c))

theorem Aop_eq (b : Fin m) (N : ℕ) (g : G K m) (s) :
    Aop b N g s = Tr (matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) ((jG g)⁻¹ * uX b (inc (LL K m N s)) * jG g) -
      matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) 1) := by
  rw [Tr_sub, Tr_one, eq_sub_iff_add_eq, Aop_apply, add_comm, ← rI_conj_uB]
  have : (tG ((jG g)⁻¹ * uX b (inc (LL K m N s)) * jG g) : G K m) = g⁻¹ * uB b (inc (LL K m N s)) * g := by
    rw [ofAdelicGL_mul, ofAdelicGL_mul, show (tG (jG g)⁻¹ : G K m) = g⁻¹ from LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
      rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_inv]), LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]; rfl
  exact (congrArg (fun x : G K m => rI x.1) this).symm

def LLv (N : ℕ) (s : Fin (rk K m) → ℝ) : Fin m → Fin m → ArchimedeanCompletionProduct K := LL K m N s
theorem norm_auxOperator_le (N : ℕ) (s : Fin (rk K m) → ℝ) : ‖LLv (K := K) (m := m) N s‖ ≤ N * (∑ l, ‖bR K l‖) * ‖s‖ := by
  have h0 : 0 ≤ (N : ℝ) * (∑ l, ‖bR K l‖) * ‖s‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun c => ?_
  show ‖∑ l, ((N : ℝ) * s (eκ (a, c, l))) • bR K l‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  have := norm_le_pi_norm s (eκ (a, c, l)); rw [Real.norm_eq_abs] at this
  have h1 : 0 ≤ ‖bR K l‖ := norm_nonneg _
  calc (N : ℝ) * |s (eκ (a, c, l))| * ‖bR K l‖ = N * ‖bR K l‖ * |s (eκ (a, c, l))| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

theorem Aop_bd (b : Fin m) (N : ℕ) {Om S : Set (GL (Fin m) (AdeleRingProduct K))} (hω : IsCompact Om)
    (hu : ∀ u ∈ Om, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (g : G K m), ∀ u ∈ Om, ∀ (t : Fin m → ℝ), ∀ y ∈ S, ∀ s : ℝ, jG g = u * aT t * y →
      (∀ x z : Fin m, x ≤ b → b < z → s ≤ t x - t z) → ‖Aop b N g‖ ≤ C * Real.exp (-s) := by
  obtain ⟨R0', hR0⟩ := (hω.union (hω.image continuous_inv)).exists_bound_of_continuousOn
    (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin m)).continuousOn
  obtain ⟨R1', hR1⟩ := (hS.union (hS.image continuous_inv)).exists_bound_of_continuousOn
    (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin m)).continuousOn
  set R0 := |R0'|; set R1 := |R1'|
  set Lc : ℝ := N * (∑ l, ‖bR K l‖)
  have R00 : 0 ≤ R0 := abs_nonneg _
  have R10 : 0 ≤ R1 := abs_nonneg _
  have L0 : 0 ≤ Lc := by positivity
  refine ⟨m * (m * (m * (R1 * (m * (m * (R0 * Lc) * R0))) * R1)), by positivity, fun g u hu' t y hy s eg hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have b1 := d1_chain b (hu u hu') ((hR0 u (.inl hu')).trans (le_abs_self _))
    ((hR0 u⁻¹ (.inr ⟨u, hu', rfl⟩)).trans (le_abs_self _)) ((hR1 y (.inl hy)).trans (le_abs_self _))
    ((hR1 y⁻¹ (.inr ⟨y, hy, rfl⟩)).trans (le_abs_self _)) t hs (LLv N x)
  rw [← eg] at b1
  rw [Aop_eq]
  refine (Tr_le _).trans ?_
  have b2 := norm_auxOperator_le (K := K) (m := m) N x
  calc (m : ℝ) * ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) ((jG g)⁻¹ * uX b (inc (LL K m N x)) * jG g) -
        matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) 1‖
      ≤ m * (m * (m * (R1 * (Real.exp (-s) * (m * (m * (R0 * ‖LLv (K := K) (m := m) N x‖) * R0)))) * R1)) :=
        mul_le_mul_of_nonneg_left b1 (by positivity)
    _ ≤ m * (m * (m * (R1 * (Real.exp (-s) * (m * (m * (R0 * (Lc * ‖x‖)) * R0)))) * R1)) := by gcongr
    _ = _ := by ring

end RankinSelbergTheory.A2
end
end
