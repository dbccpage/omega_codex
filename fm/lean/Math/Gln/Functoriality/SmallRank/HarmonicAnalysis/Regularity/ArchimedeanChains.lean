import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Smoothing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.IteratedDifferences
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.RealGroups.PrincipalSeries.FiniteVectors
section
open Matrix Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem I_norm : ‖matL (1 : GL ι (R × B))‖ ≤ 1 := by
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i => pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun j => ?_
  show ‖((1 : Matrix ι ι (R × B)) i j).1‖ ≤ 1
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]
theorem mat_le (g : GL ι (R × B)) : ‖matL g‖ ≤ 1 + d1 g := by
  have : matL g = matL (1 : GL ι (R × B)) + (matL g - matL (1 : GL ι (R × B))) := by abel
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add I_norm le_rfl)
theorem matL_mul_one (g : GL ι (R × B)) : mL (matL g) (matL (1 : GL ι (R × B))) = matL g := by
  rw [← archimedeanMatrix_mul₂, mul_one]
theorem one_mul_matL (g : GL ι (R × B)) : mL (matL (1 : GL ι (R × B))) (matL g) = matL g := by
  rw [← archimedeanMatrix_mul₂, one_mul]
theorem d1_mul (u w : GL ι (R × B)) : d1 (u * w) ≤ d1 u + (Fintype.card ι : ℝ) * (‖matL u‖ * d1 w) := by
  have : matL (u * w) - matL (1 : GL ι (R × B)) = (matL u - matL (1 : GL ι (R × B))) +
      mL (matL u) (matL w - matL (1 : GL ι (R × B))) := by
    rw [matrixMul_sub_right, matL_mul_one, archimedeanMatrix_mul₂]; abel
  show ‖matL (u * w) - matL (1 : GL ι (R × B))‖ ≤ _
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_matrixMul_le₂ _ _))
theorem d1_mul' (u w : GL ι (R × B)) : d1 (u * w) ≤ d1 w + (Fintype.card ι : ℝ) * (d1 u * ‖matL w‖) := by
  have : matL (u * w) - matL (1 : GL ι (R × B)) = (matL w - matL (1 : GL ι (R × B))) +
      mL (matL u - matL (1 : GL ι (R × B))) (matL w) := by
    rw [matrixMul_sub_left₂, one_mul_matL, archimedeanMatrix_mul₂]; abel
  show ‖matL (u * w) - matL (1 : GL ι (R × B))‖ ≤ _
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_matrixMul_le₂ _ _))
theorem distToOne_le_archSize (g : GL ι (R × B)) : d1 g ≤ dL g := le_max_left _ _
theorem distToOne_inv_le_archSize (g : GL ι (R × B)) : d1 g⁻¹ ≤ dL g := le_max_right _ _
theorem d1_nn (g : GL ι (R × B)) : 0 ≤ d1 g := norm_nonneg _
theorem dL_mul_le {u w : GL ι (R × B)} (hu : dL u ≤ 1) : dL (u * w) ≤ dL u + 2 * (Fintype.card ι : ℝ) * dL w := by
  have c0 : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have n1 : ‖matL u‖ ≤ 2 := (mat_le u).trans (by linarith [distToOne_le_archSize u])
  have n2 : ‖matL u⁻¹‖ ≤ 2 := (mat_le u⁻¹).trans (by linarith [distToOne_inv_le_archSize u])
  refine max_le ((d1_mul u w).trans ?_) ?_
  · have := mul_le_mul n1 (distToOne_le_archSize w) (d1_nn w) zero_le_two
    nlinarith [distToOne_le_archSize u, mul_le_mul_of_nonneg_left this c0]
  · rw [_root_.mul_inv_rev]
    refine (d1_mul' w⁻¹ u⁻¹).trans ?_
    have := mul_le_mul (distToOne_inv_le_archSize w) n2 (norm_nonneg _) ((d1_nn _).trans (distToOne_inv_le_archSize w))
    nlinarith [distToOne_inv_le_archSize u, mul_le_mul_of_nonneg_left this c0]
theorem d1_conj {w : GL ι (R × B)} (hw : dL w ≤ 1) (z : GL ι (R × B)) : d1 (w⁻¹ * z * w) ≤ 4 * (Fintype.card ι : ℝ) ^ 2 * d1 z := by
  have c0 : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have n1 : ‖matL w‖ ≤ 2 := (mat_le w).trans (by linarith [distToOne_le_archSize w])
  have n2 : ‖matL w⁻¹‖ ≤ 2 := (mat_le w⁻¹).trans (by linarith [distToOne_inv_le_archSize w])
  have : matL (w⁻¹ * z * w) - matL (1 : GL ι (R × B)) =
      mL (mL (matL w⁻¹) (matL z - matL (1 : GL ι (R × B)))) (matL w) := by
    rw [matrixMul_sub_right, matL_mul_one, matrixMul_sub_left₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, inv_mul_cancel]
  show ‖matL (w⁻¹ * z * w) - matL (1 : GL ι (R × B))‖ ≤ _
  rw [this]
  refine (norm_matrixMul_le₂ _ _).trans ?_
  have h1 := norm_matrixMul_le₂ (matL w⁻¹) (matL z - matL (1 : GL ι (R × B)))
  have h2 : ‖mL (matL w⁻¹) (matL z - matL (1 : GL ι (R × B)))‖ ≤ (Fintype.card ι : ℝ) * (2 * d1 z) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 (d1_nn z)) c0)
  calc _ ≤ (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) * (2 * d1 z)) * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul h2 n1 (norm_nonneg _) (mul_nonneg c0 (mul_nonneg zero_le_two (d1_nn z)))) c0
    _ = _ := by ring
theorem dL_conj_le {w : GL ι (R × B)} (hw : dL w ≤ 1) (z : GL ι (R × B)) : dL (w⁻¹ * z * w) ≤ 4 * (Fintype.card ι : ℝ) ^ 2 * dL z := by
  have c0 : 0 ≤ 4 * (Fintype.card ι : ℝ) ^ 2 := by positivity
  refine max_le ((d1_conj hw z).trans (mul_le_mul_of_nonneg_left (distToOne_le_archSize z) c0)) ?_
  have : (w⁻¹ * z * w)⁻¹ = w⁻¹ * z⁻¹ * w := by group
  rw [this]
  exact (d1_conj hw z⁻¹).trans (mul_le_mul_of_nonneg_left (distToOne_inv_le_archSize z) c0)
theorem d1_inv {g : GL ι (R × B)} (h : (Fintype.card ι : ℝ) * d1 g ≤ 1 / 2) : d1 g⁻¹ ≤ 2 * (Fintype.card ι : ℝ) * d1 g := by
  have c0 : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have e : matL g⁻¹ - matL (1 : GL ι (R × B)) = - mL (matL g⁻¹) (matL g - matL (1 : GL ι (R × B))) := by
    rw [matrixMul_sub_right, matL_mul_one, ← archimedeanMatrix_mul₂, inv_mul_cancel]; abel
  have h1 : d1 g⁻¹ ≤ (Fintype.card ι : ℝ) * (‖matL g⁻¹‖ * d1 g) := by
    show ‖matL g⁻¹ - matL (1 : GL ι (R × B))‖ ≤ _
    rw [e, norm_neg]
    exact norm_matrixMul_le₂ _ _
  have h2 := mat_le g⁻¹
  have h3 : (Fintype.card ι : ℝ) * (‖matL g⁻¹‖ * d1 g) ≤ (Fintype.card ι : ℝ) * d1 g * (1 + d1 g⁻¹) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg c0 (d1_nn g))
    nlinarith
  nlinarith [d1_nn g⁻¹, mul_nonneg c0 (d1_nn g), mul_nonneg (d1_nn g⁻¹) (mul_nonneg c0 (d1_nn g))]
theorem dL_le_mul_d1 {g : GL ι (R × B)} (h : (Fintype.card ι : ℝ) * d1 g ≤ 1 / 2) : dL g ≤ (2 * (Fintype.card ι : ℝ) + 1) * d1 g :=
  max_le (by nlinarith [d1_nn g, show 0 ≤ (Fintype.card ι : ℝ) by positivity]) ((d1_inv h).trans (by nlinarith [d1_nn g]))
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open Matrix Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
variable (B) in
def cM : Matrix ι ι R →* Matrix ι ι (R × B) where
  toFun M := Matrix.of fun i j => (M i j, (1 : Matrix ι ι B) i j)
  map_one' := by
    ext i j
    · show (1 : Matrix ι ι R) i j = ((1 : Matrix ι ι (R × B)) i j).1
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    · show (1 : Matrix ι ι B) i j = ((1 : Matrix ι ι (R × B)) i j).2
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
  map_mul' M M' := by
    ext i j
    · show (M * M') i j = _
      rw [Matrix.mul_apply, Matrix.mul_apply, Prod.fst_sum]; rfl
    · show (1 : Matrix ι ι B) i j = _
      have := congrFun (congrFun (mul_one (1 : Matrix ι ι B)) i) j
      rw [Matrix.mul_apply] at this
      rw [Matrix.mul_apply, Prod.snd_sum]
      exact this.symm
variable (B) in
def inG : GL ι R →* GL ι (R × B) := Units.map (cM B)
theorem matL_archimedean_inclusion (u : GL ι R) : matL (inG B u) = fun i j => u.val i j := rfl
theorem pF_inG_eq_one (u : GL ι R) : pF (inG B u) = 1 := Units.ext (Matrix.ext fun i j => rfl)
theorem archimedean_proj_inclusion (u : GL ι R) : pI (inG B u) = u := Units.ext (Matrix.ext fun i j => rfl)
theorem inclusion_archimedean_proj {y : GL ι (R × B)} (h : pF y = 1) : inG B (pI y) = y :=
  p_ext (archimedean_proj_inclusion _) ((pF_inG_eq_one _).trans h.symm)
theorem continuous_archimedean_inclusion : Continuous (inG B : GL ι R → _) :=
  Continuous.units_map _ (continuous_matrix fun i j => (continuous_apply_apply i j).prodMk continuous_const)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem unit_near (Y : ι → ι → R) (h : (Fintype.card ι : ℝ) * ‖Y‖ < 1) : IsUnit (1 + Matrix.of Y : Matrix ι ι R) := by
  have : CompleteSpace R := FiniteDimensional.complete ℝ R
  have : CompleteSpace (Matrix ι ι R) := FiniteDimensional.complete ℝ _
  have hn : ‖(-Matrix.of Y : Matrix ι ι R)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt ?_ h
    have h1 : ‖(Matrix.of Y : Matrix ι ι R)‖₊ ≤ (Fintype.card ι : NNReal) * ‖Y‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      calc ∑ j, ‖Matrix.of Y i j‖₊ ≤ ∑ j : ι, ‖Y‖₊ := Finset.sum_le_sum fun j _ =>
            (nnnorm_le_pi_nnnorm (Y i) j).trans (nnnorm_le_pi_nnnorm Y i)
        _ = _ := by simp
    exact_mod_cast NNReal.coe_le_coe.2 h1
  have := (Units.oneSub _ hn).isUnit
  rwa [Units.val_oneSub, sub_neg_eq_add] at this
theorem matL_one : matL (1 : GL ι (R × B)) = fun i j => (1 : Matrix ι ι R) i j := by
  rw [← map_one (inG B)]; rfl
theorem ext_L {a b : GL ι (R × B)} (h1 : pF a = 1) (h2 : pF b = 1) (h : matL a = matL b) : a = b :=
  p_ext (Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)) (h1.trans h2.symm)
theorem chain {y : GL ι (R × B)} (hy : pF y = 1) {ε : ℝ} (hε : 0 ≤ ε) (hd : dL y ≤ ε)
    (hs : 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε ≤ 1) (N : ℕ) (hN : 0 < N) :
    ∃ w : ℕ → GL ι (R × B), w 0 = 1 ∧ w N = y ∧ ∀ i < N, (pF (w i) = 1 ∧ dL (w i) ≤ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε) ∧
      pF ((w i)⁻¹ * w (i + 1)) = 1 ∧ dL ((w i)⁻¹ * w (i + 1)) ≤ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε / N := by
  set a : ℝ := (Fintype.card ι : ℝ) with ha
  have a0 : 0 ≤ a := by positivity
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set Yf : ι → ι → R := matL y - matL (1 : GL ι (R × B)) with hYf
  have hY : ‖Yf‖ ≤ ε := (distToOne_le_archSize y).trans hd
  have s1 : a * ε ≤ 1 / 4 := by nlinarith [mul_nonneg a0 hε, mul_nonneg (mul_nonneg a0 a0) hε]
  have s2 : a * a * ε ≤ 1 / 4 := by nlinarith [mul_nonneg a0 hε, mul_nonneg (mul_nonneg a0 a0) hε]
  let τ : ℕ → ℝ := fun i => min ((i : ℝ) / N) 1
  have t0 : ∀ i, 0 ≤ τ i := fun i => le_min (by positivity) zero_le_one
  have t1 : ∀ i, τ i ≤ 1 := fun i => min_le_right _ _
  have hn : ∀ i, ‖τ i • Yf‖ ≤ ε := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (t0 i)]
    nlinarith [t0 i, t1 i, norm_nonneg Yf]
  have hu : ∀ i, IsUnit (1 + Matrix.of (τ i • Yf) : Matrix ι ι R) := fun i =>
    unit_near _ (by nlinarith [mul_le_mul_of_nonneg_left (hn i) a0])
  let w : ℕ → GL ι (R × B) := fun i => inG B (hu i).unit
  have hF : ∀ i, pF (w i) = 1 := fun i => pF_inG_eq_one _
  have hm : ∀ i, matL (w i) = matL (1 : GL ι (R × B)) + τ i • Yf := fun i => by
    rw [matL_one]; rfl
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = 1 := by simp [τ, div_self N0.ne']
  refine ⟨w, ext_L (hF 0) (map_one _) (by rw [hm, hτ0]; simp), ext_L (hF N) hy (by rw [hm, hτN, hYf]; simp),
    fun i hi => ?_⟩
  have hi' : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hi
  have e1 : τ i = (i : ℝ) / N := min_eq_left ((div_le_one N0).2 (by linarith))
  have e2 : τ (i + 1) = ((i : ℝ) + 1) / N := by
    have : τ (i + 1) = (((i + 1 : ℕ) : ℝ)) / N := min_eq_left ((div_le_one N0).2 (by push_cast; linarith))
    rw [this]; push_cast; rfl
  have d : ∀ j, d1 (w j) ≤ ε := fun j => by
    show ‖matL (w j) - matL (1 : GL ι (R × B))‖ ≤ _
    rw [hm]; simpa using hn j
  have c1 : ∀ j, a * d1 (w j) ≤ 1 / 2 := fun j => by nlinarith [mul_le_mul_of_nonneg_left (d j) a0]
  have hfF : pF ((w i)⁻¹ * w (i + 1)) = 1 := by rw [map_mul, map_inv, hF, hF]; simp
  have di : d1 (w i)⁻¹ ≤ 2 * a * ε := (d1_inv (c1 i)).trans (by nlinarith [mul_le_mul_of_nonneg_left (d i) a0])
  have nw : ‖matL (w i)⁻¹‖ ≤ 2 := (mat_le _).trans (by linarith)
  have eZ : matL ((w i)⁻¹ * w (i + 1)) - matL (1 : GL ι (R × B)) = mL (matL (w i)⁻¹) ((1 / (N : ℝ)) • Yf) := by
    have h1 : (1 / (N : ℝ)) • Yf = matL (w (i + 1)) - matL (w i) := by
      rw [hm, hm, e1, e2, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      field_simp
      ring
    rw [h1, matrixMul_sub_right, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, inv_mul_cancel]
  have dz : d1 ((w i)⁻¹ * w (i + 1)) ≤ 2 * a * ε / N := by
    show ‖matL ((w i)⁻¹ * w (i + 1)) - matL (1 : GL ι (R × B))‖ ≤ _
    rw [eZ]
    refine (norm_matrixMul_le₂ _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖matL (w i)⁻¹‖ * (1 / (N : ℝ) * ‖Yf‖) ≤ 2 * (1 / (N : ℝ) * ε) :=
      mul_le_mul nw (mul_le_mul_of_nonneg_left hY (by positivity)) (by positivity) zero_le_two
    calc a * (‖matL (w i)⁻¹‖ * (1 / (N : ℝ) * ‖Yf‖)) ≤ a * (2 * (1 / (N : ℝ) * ε)) := mul_le_mul_of_nonneg_left h2 a0
      _ = _ := by ring
  have q0 : 2 * a * ε / N ≤ 2 * a * ε := div_le_self (by positivity) N1
  have cz : a * d1 ((w i)⁻¹ * w (i + 1)) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (dz.trans q0) a0]
  refine ⟨⟨hF i, (dL_le_mul_d1 (c1 i)).trans ?_⟩, hfF, (dL_le_mul_d1 cz).trans ?_⟩
  · have := mul_le_mul_of_nonneg_left (d i) (show 0 ≤ 2 * a + 1 by positivity)
    nlinarith [mul_nonneg a0 hε, mul_nonneg (mul_nonneg a0 a0) hε]
  · have := mul_le_mul_of_nonneg_left dz (show 0 ≤ 2 * a + 1 by positivity)
    refine this.trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ N0.le
    nlinarith [mul_nonneg a0 hε, mul_nonneg (mul_nonneg a0 a0) hε]
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open Matrix Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem archSize_one : dL (1 : GL ι (R × B)) = 0 := by
  simp [dL, d1]
theorem sz_shift {Kb : ℝ} {t k u : GL ι (R × B)} {h : ℝ} (ht : IsArchimedeanOfSize t h) (hK0 : 0 ≤ Kb) (hk : ‖matL k‖ ≤ Kb)
    (hk' : ‖matL k⁻¹‖ ≤ Kb) (hF : pF u = 1) (hu : dL u ≤ 1) :
    IsArchimedeanOfSize (t * (k * u * k⁻¹)) (h + Real.log (1 + (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (Kb * 2) * Kb)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  set a : ℝ := (Fintype.card ι : ℝ)
  have a0 : 0 ≤ a := by positivity
  set Q : ℝ := a * (a * (Kb * 2) * Kb)
  have Q0 : 0 ≤ Q := by positivity
  have pos : 0 < 1 + a * Q := by positivity
  have n1 : ‖matL u‖ ≤ 2 := (mat_le u).trans (by linarith [distToOne_le_archSize u])
  have n2 : ‖matL u⁻¹‖ ≤ 2 := (mat_le u⁻¹).trans (by linarith [distToOne_inv_le_archSize u])
  have e0 : Real.exp (h + Real.log (1 + a * Q)) = Real.exp h * (1 + a * Q) := by
    rw [Real.exp_add, Real.exp_log pos]
  have m1 := mat3 k u k⁻¹ hk n1 hk'
  have m2 := mat3 k u⁻¹ k⁻¹ hk n2 hk'
  have eh := Real.exp_pos h
  refine ⟨by rw [map_mul, h1, map_mul, map_mul, hF]; simp, add_nonneg h2 (Real.log_nonneg (by nlinarith [mul_nonneg a0 Q0])), ?_, ?_⟩
  · rw [e0, archimedeanMatrix_mul₂]
    refine (norm_matrixMul_le₂ _ _).trans ?_
    have := mul_le_mul h3 m1 (norm_nonneg _) eh.le
    nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg a0 (mul_nonneg eh.le Q0), eh]
  · rw [e0, show (t * (k * u * k⁻¹))⁻¹ = k * u⁻¹ * k⁻¹ * t⁻¹ by group, archimedeanMatrix_mul₂]
    refine (norm_matrixMul_le₂ _ _).trans ?_
    have := mul_le_mul m2 h4 (norm_nonneg _) Q0
    nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg a0 (mul_nonneg eh.le Q0), eh]
theorem mixed {f : GL ι (R × B) → ℂ} (hf : Sm f) {Ω₁ Ω₂ : Set (GL ι (R × B))} (h1 : IsCompact Ω₁) (h2 : IsCompact Ω₂) :
    ∃ p : ℝ, 0 ≤ p ∧ (∀ J : ℕ, ∃ C ε0 : ℝ, 0 ≤ C ∧ 0 < ε0 ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h →
      ∀ (ε σ : ℝ) (l : List (GL ι (R × B))) (z : GL ι (R × B)), 0 < σ → σ ≤ ε → ε ≤ ε0 → pF z = 1 → dL z ≤ σ →
        l.length = J → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ ε) →
        ‖IteratedDifference₅ (sm (l ++ [z])) (fun y => f (x * t * k * y)) 1‖ ≤ C * ε ^ J * σ * Real.exp (p * h)) := by
  obtain ⟨p, p0, hp⟩ := hf.diff _ _ h1 h2
  refine ⟨p, p0, fun J => ?_⟩
  obtain ⟨C1, ε1, C10, e10, H⟩ := hp (J + 1)
  have mc : Continuous (matL : GL ι (R × B) → _) := continuous_archimedeanMatrix₂
  obtain ⟨K1, hK1⟩ := h2.exists_bound_of_continuousOn mc.continuousOn
  obtain ⟨K2, hK2⟩ := h2.exists_bound_of_continuousOn (mc.comp continuous_inv).continuousOn
  set Kb : ℝ := max (max K1 K2) 0
  have Kb0 : 0 ≤ Kb := le_max_right _ _
  set a : ℝ := (Fintype.card ι : ℝ) with ha
  have a0 : 0 ≤ a := by positivity
  set κ : ℝ := 4 * (a + 1) ^ 2 with hκ
  have κ1 : 1 ≤ κ := by nlinarith
  set c : ℝ := 4 * a ^ 2 + 1 with hc
  have c1 : 1 ≤ c := by nlinarith [sq_nonneg a]
  have c0 : 0 < c := by linarith
  set M : ℝ := κ * c ^ J with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le κ1 (one_le_pow₀ c1)
  set c₀ : ℝ := Real.log (1 + a * (a * (a * (Kb * 2) * Kb)))
  refine ⟨(2 * M) ^ J * C1 * Real.exp (p * c₀), min ε1 (1 / (κ * (1 + 2 * a * J))), by positivity,
    lt_min e10 (by positivity), fun x hx k hk t h ht ε σ l z s0 hse he hz hzd hl hyl => ?_⟩
  have ε0 : 0 < ε := s0.trans_le hse
  have e1 : ε ≤ ε1 := he.trans (min_le_left _ _)
  have D0 : 0 < κ * (1 + 2 * a * J) := by positivity
  have e2 : ε * (κ * (1 + 2 * a * J)) ≤ 1 := (le_div_iff₀ D0).1 (he.trans (min_le_right _ _))
  have kε : κ * ε ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg a0 (Nat.cast_nonneg J)) (mul_nonneg ε0.le (by linarith : 0 ≤ κ))]
  set η : ℝ := 2 * a * (κ * ε) with hη
  have Jη : J * η ≤ 1 := by
    have : (J : ℝ) * η = ε * (κ * (2 * a * J)) := by rw [hη]; ring
    rw [this]; nlinarith [mul_pos ε0 (by linarith : 0 < κ)]
  let Cl : ℝ → Set (GL ι (R × B)) := fun δ => {y | pF y = 1 ∧ dL y ≤ δ}
  let N : ℕ := ⌈M * ε / σ⌉₊
  have hq : 1 ≤ M * ε / σ := (one_le_div s0).2 (by nlinarith)
  have N1 : M * ε / σ ≤ N := Nat.le_ceil _
  have Npos : 0 < N := Nat.cast_pos.1 (by linarith : (0 : ℝ) < N)
  have N2 : (N : ℝ) ≤ 2 * M * ε / σ := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ M * ε / σ)).le
    have e : 2 * M * ε / σ = M * ε / σ + M * ε / σ := by ring
    rw [e]; linarith
  set A0 : ℝ := C1 * σ ^ (J + 1) * Real.exp (p * (h + c₀))
  have base : ∀ q : List (GL ι (R × B)), q.length = J → (∀ y ∈ q, y ∈ Cl (σ / c ^ 0)) → ∀ u ∈ Cl (J * η),
      ‖IteratedDifference₅ (sm (q ++ [z])) (fun y => f (x * t * k * y)) u‖ ≤ A0 := fun q hq hqc u hu => by
    have e := iteratedDiff_mul_left (q ++ [z]) (fun y => f (x * t * k * y)) u 1
    rw [mul_one] at e
    rw [← e]
    have hs := sz_shift (k := k) (u := u) ht Kb0 ((hK1 k hk).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hK2 k hk).trans ((le_max_right _ _).trans (le_max_left _ _))) hu.1 (hu.2.trans Jη)
    have := H x hx k hk _ _ hs σ (q ++ [z]) s0.le (hse.trans e1) (by simp [hq]) (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · have h' := hqc y hy
        exact ⟨h'.1, by simpa using h'.2⟩
      · rw [List.mem_singleton.1 hy]; exact ⟨hz, hzd⟩)
    have e3 : (fun y => f (x * t * k * (u * y))) = fun y => f (x * (t * (k * u * k⁻¹)) * k * y) :=
      funext fun y => by congr 1; group
    rw [e3]
    exact this
  have Bd := sub_bound (fun y => f (x * t * k * y)) [z] (fun r => Cl (σ / c ^ r)) (Cl (κ * ε)) (Cl ε)
    (fun m => Cl (m * η)) N J A0 ?_ ?_ ?_ base l [] 1 (by simpa using hl) (fun y hy => hyl y hy) (by simp)
    ⟨map_one _, by simp [archSize_one]⟩
  · have e4 : ([] : List (GL ι (R × B))) ++ l ++ [z] = l ++ [z] := by simp
    rw [e4, hl] at Bd
    refine Bd.trans ?_
    have A00 : 0 ≤ A0 := by positivity
    calc (N : ℝ) ^ J * A0 ≤ (2 * M * ε / σ) ^ J * A0 := by gcongr
      _ = _ := by
        simp only [A0, mul_add, Real.exp_add]
        have : σ ^ J ≠ 0 := by positivity
        rw [div_pow, mul_pow, mul_pow, pow_succ]
        field_simp
  · rintro r w y ⟨w1, w2⟩ ⟨y1, y2⟩
    refine ⟨by rw [map_mul, map_mul, map_inv, y1, w1]; simp, (dL_conj_le (w2.trans kε) y).trans ?_⟩
    have q1 : 4 * a ^ 2 ≤ c := by linarith
    have : 0 ≤ dL y := (d1_nn y).trans (distToOne_le_archSize y)
    calc 4 * a ^ 2 * dL y ≤ c * (σ / c ^ (r + 1)) := mul_le_mul q1 y2 this c0.le
      _ = σ / c ^ r := by rw [pow_succ]; field_simp
  · rintro y ⟨y1, y2⟩
    obtain ⟨w, w0, wN, hw⟩ := chain y1 ε0.le y2 (by nlinarith) N Npos
    refine ⟨w, w0, wN, fun i hi => ⟨(hw i hi).1, fun r hr => ⟨(hw i hi).2.1, (hw i hi).2.2.trans ?_⟩⟩⟩
    have Np : (0 : ℝ) < N := Nat.cast_pos.2 Npos
    have hcr : c ^ r ≤ c ^ J := pow_le_pow_right₀ c1 hr
    have hcr0 : 0 < c ^ r := by positivity
    rw [div_le_div_iff₀ Np hcr0]
    have : M * ε ≤ N * σ := (div_le_iff₀ s0).1 N1
    calc κ * ε * c ^ r ≤ κ * ε * c ^ J := by gcongr
      _ = M * ε := by rw [hM]; ring
      _ ≤ N * σ := this
      _ = _ := by ring
  · rintro m hm u w ⟨u1, u2⟩ ⟨w1, w2⟩
    have hmJ : (m : ℝ) + 1 ≤ J := by exact_mod_cast hm
    have η0 : 0 ≤ η := by positivity
    have u3 : dL u ≤ 1 := u2.trans ((mul_le_mul_of_nonneg_right (by linarith) η0).trans Jη)
    refine ⟨by rw [map_mul, u1, w1]; simp, (dL_mul_le u3).trans ?_⟩
    push_cast
    have := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ 2 * a)
    nlinarith
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open Matrix Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
structure IsArchimedeanCurve (e : ℝ → GL ι (R × B)) : Prop where
  zero : e 0 = 1
  fin : ∀ t, pF (e t) = 1
  small : ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t, |t| ≤ r → dL (e t) ≤ c * |t|
theorem tendsto_iteratedDiff {α Y : Type} (L : List (α → α)) {Fl : Filter Y} {φ : Y → α → ℂ} {φ0 : α → ℂ}
    (h : ∀ x, Tendsto (fun s => φ s x) Fl (𝓝 (φ0 x))) (x : α) :
    Tendsto (fun s => IteratedDifference₅ L (φ s) x) Fl (𝓝 (IteratedDifference₅ L φ0 x)) := by
  induction L generalizing x with
  | nil => exact h x
  | cons t L ih => exact (ih _).sub (ih _)
theorem continuous_dL : Continuous (dL : GL ι (R × B) → ℝ) := by
  have mc : Continuous (matL : GL ι (R × B) → _) := continuous_archimedeanMatrix₂
  exact ((mc.sub continuous_const).norm).max (((mc.comp continuous_inv).sub continuous_const).norm)
theorem cont_of {D : GL ι (R × B) → ℂ} (hfin : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ x, D (x * w) = D x)
    (hL : ∀ g, ∃ C ε0 : ℝ, 0 < ε0 ∧ ∀ y, pF y = 1 → dL y ≤ ε0 → ‖D (g * y) - D g‖ ≤ C * dL y) : Continuous D := by
  have pc : Continuous (pI : GL ι (R × B) → _) := SymplecticTransfer.glMap_cont continuous_fst
  let a : GL ι (R × B) → GL ι (R × B) := fun w => inG B (pI w)
  have ac : Continuous a := continuous_archimedean_inclusion.comp pc
  have a1 : a 1 = 1 := by simp [a]
  let b : GL ι (R × B) → GL ι (R × B) := fun w => (a w)⁻¹ * w
  have bc : Continuous b := ac.inv.mul continuous_id
  have b1 : b 1 = 1 := by simp [b, a1]
  have pb : ∀ w, pI (b w) = 1 := fun w => by simp [b, a, archimedean_proj_inclusion]
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨C, ε0, e0, H⟩ := hL g
  have dc : Tendsto (fun w => dL (a w)) (𝓝 1) (𝓝 0) := by
    have : Tendsto (fun w => dL (a w)) (𝓝 1) (𝓝 (dL (a 1))) := (continuous_dL.comp ac).tendsto 1
    rwa [a1, archSize_one] at this
  have main : Tendsto (fun w => D (g * w)) (𝓝 1) (𝓝 (D g)) := by
    have e1 : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), ‖D (g * w) - D g‖ ≤ C * dL (a w) := by
      have t := bc.tendsto (1 : GL ι (R × B))
      rw [b1] at t
      filter_upwards [t.eventually hfin, dc.eventually (ge_mem_nhds e0)] with w h1 h2
      have e : g * w = g * a w * b w := by simp [b, mul_assoc]
      rw [e, h1 (pb w)]
      exact H _ (pF_inG_eq_one _) h2
    have z : Tendsto (fun w => C * dL (a w)) (𝓝 1) (𝓝 0) := by simpa using dc.const_mul C
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) e1 z)
  have t : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 (g⁻¹ * g)) :=
      (continuous_const.mul continuous_id : Continuous fun x : GL ι (R × B) => g⁻¹ * x).tendsto g
    rwa [inv_mul_cancel] at this
  have := main.comp t
  refine this.congr fun x => ?_
  simp
theorem sz_one : IsArchimedeanOfSize (1 : GL ι (R × B)) 0 := ⟨map_one _, le_rfl, by simpa using I_norm, by simpa using I_norm⟩
theorem smooth_deriv_archimedeanCurve {e : ℝ → GL ι (R × B)} (he : IsArchimedeanCurve e) {f D : GL ι (R × B) → ℂ} (hf : Sm f)
    (hd : ∀ g, HasDerivAt (fun t => f (g * e t)) (D g) 0) : Sm D := by
  obtain ⟨ce, re, ce0, re0, hce⟩ := he.small
  have hdiff : ∀ Ω₁ Ω₂ : Set (GL ι (R × B)), IsCompact Ω₁ → IsCompact Ω₂ → ∃ p : ℝ, 0 ≤ p ∧ ∀ J : ℕ, ∃ C ε0 : ℝ,
      0 ≤ C ∧ 0 < ε0 ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ∀ (ε : ℝ) (l : List (GL ι (R × B))), 0 ≤ ε → ε ≤ ε0 →
        l.length = J → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ ε) →
        ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => D (x * t * k * y)) 1‖ ≤ C * ε ^ J * Real.exp (p * h) := by
    intro Ω₁ Ω₂ h1 h2
    obtain ⟨p, p0, hp⟩ := mixed hf h1 h2
    refine ⟨p, p0, fun J => ?_⟩
    obtain ⟨C, ε0, C0, e0, H⟩ := hp J
    have pos : ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ∀ (ε : ℝ) (l : List (GL ι (R × B))), 0 < ε → ε ≤ ε0 →
        l.length = J → (∀ y ∈ l, pF y = 1 ∧ dL y ≤ ε) →
        ‖IteratedDifference₅ (sm l) (fun y => D (x * t * k * y)) 1‖ ≤ C * ce * ε ^ J * Real.exp (p * h) := by
      intro x hx k hk t h ht ε l εp he1 hl hy
      set g := x * t * k
      let φ : ℝ → GL ι (R × B) → ℂ := fun s y => (f (g * (y * e s)) - f (g * y)) * (s⁻¹ : ℂ)
      have lim : ∀ y, Tendsto (fun s => φ s y) (𝓝[≠] 0) (𝓝 (D (g * y))) := fun y => by
        have := (hd (g * y)).tendsto_slope_zero
        simp only [zero_add, he.zero, mul_one] at this
        refine this.congr fun s => ?_
        simp only [φ, mul_assoc, Complex.real_smul]
        push_cast
        ring
      have T := tendsto_iteratedDiff (sm l) lim 1
      refine le_of_tendsto T.norm ?_
      have ev : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ re ∧ ce * |s| ≤ ε := by
        have c : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
        have c' : Tendsto (fun s : ℝ => ce * |s|) (𝓝 0) (𝓝 0) := by simpa using c.const_mul ce
        exact nhdsWithin_le_nhds ((c.eventually (ge_mem_nhds re0)).and (c'.eventually (ge_mem_nhds εp)))
      filter_upwards [ev, self_mem_nhdsWithin] with s hs hs0
      have s0 : 0 < |s| := abs_pos.2 hs0
      have σ0 : 0 < ce * |s| := by positivity
      have e1 : IteratedDifference₅ (sm l) (φ s) 1 = IteratedDifference₅ (sm (l ++ [e s])) (fun y => f (g * y)) 1 * (s⁻¹ : ℂ) := by
        have : sm (l ++ [e s]) = sm l ++ [fun u => u * e s] := by simp
        rw [this, iteratedDifference_append_singleton₂, ← iteratedDifference_mul_const]
      rw [e1, norm_mul]
      have := H x hx k hk t h ht ε (ce * |s|) l (e s) σ0 hs.2 he1 (he.fin s) (hce s hs.1) hl hy
      have n : ‖((s⁻¹ : ℝ) : ℂ)‖ = |s|⁻¹ := by simp
      push_cast at n ⊢
      rw [n]
      calc _ ≤ C * ε ^ J * (ce * |s|) * Real.exp (p * h) * |s|⁻¹ := by gcongr
        _ = _ := by field_simp
    refine ⟨C * ce, ε0 / 2, by positivity, by positivity, fun x hx k hk t h ht ε l a0 a1 hl hy => ?_⟩
    have lim : Tendsto (fun δ : ℝ => C * ce * (ε + δ) ^ J * Real.exp (p * h)) (𝓝[>] 0)
        (𝓝 (C * ce * ε ^ J * Real.exp (p * h))) := by
      have : Continuous fun δ : ℝ => C * ce * (ε + δ) ^ J * Real.exp (p * h) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ ε0 / 2 := nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
    filter_upwards [ev, self_mem_nhdsWithin] with δ h1 h2
    have h2' : 0 < δ := h2
    exact pos x hx k hk t h ht (ε + δ) l (by linarith) (by linarith) hl fun y hy' =>
      ⟨(hy y hy').1, (hy y hy').2.trans (by linarith)⟩
  have hfin : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ x, D (x * w) = D x := by
    filter_upwards [hf.fin] with w h hw x
    have e1 : (fun t => f (x * w * e t)) = fun t => f (x * e t) := funext fun t => by
      rw [mul_assoc, fin_comm (he.fin t) hw, ← mul_assoc, h hw]
    have := hd (x * w)
    rw [e1] at this
    exact this.unique (hd x)
  refine ⟨cont_of hfin fun g => ?_, hfin, hdiff⟩
  obtain ⟨p, p0, hp⟩ := hdiff {g} {1} isCompact_singleton isCompact_singleton
  obtain ⟨C, ε0, C0, e0, H⟩ := hp 1
  refine ⟨C, ε0, e0, fun y y1 y2 => ?_⟩
  have := H g rfl 1 rfl 1 0 sz_one (dL y) [y] ((d1_nn y).trans (distToOne_le_archSize y)) y2 rfl (fun y' hy' => by rw [List.mem_singleton.1 hy']; exact ⟨y1, le_rfl⟩)
  simpa [IteratedDifference₅] using this
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open Filter Topology Asymptotics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
variable {ψ : ℝ → ℂ} {C r : ℝ}
theorem nat_step (C0 : 0 ≤ C) (H : ∀ h k, |h| ≤ r → |k| ≤ r → ‖ψ (h + k) - ψ h - ψ k‖ ≤ C * |h| * |k|) (ψ0 : ψ 0 = 0)
    (h : ℝ) (m : ℕ) (hm : (m : ℝ) * |h| ≤ r) (hr : |h| ≤ r) : ‖ψ (m * h) - m * ψ h‖ ≤ C * ((m : ℝ) * |h|) ^ 2 := by
  induction m with
  | zero => simp [ψ0]
  | succ m ih =>
    push_cast at hm ⊢
    have a0 := abs_nonneg h
    have hm' : (m : ℝ) * |h| ≤ r := by nlinarith
    have a1 := H (m * h) h (by rw [abs_mul, Nat.abs_cast]; exact hm') hr
    rw [abs_mul, Nat.abs_cast] at a1
    have e : ψ ((m + 1) * h) - (m + 1) * ψ h = (ψ (m * h + h) - ψ (m * h) - ψ h) + (ψ (m * h) - m * ψ h) := by
      rw [show ((m : ℝ) + 1) * h = m * h + h by ring]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add a1 (ih hm')).trans ?_)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : C * ((m : ℝ) * |h|) * |h| + C * ((m : ℝ) * |h|) ^ 2 ≤ C * (((m : ℝ) + 1) * |h|) ^ 2 := by
      have : ((m : ℝ) * |h|) * |h| + ((m : ℝ) * |h|) ^ 2 ≤ (((m : ℝ) + 1) * |h|) ^ 2 := by nlinarith [mul_nonneg m0 (mul_nonneg a0 a0), mul_nonneg a0 a0]
      nlinarith
    exact this
def sl (ψ : ℝ → ℂ) (r : ℝ) (n : ℕ) : ℂ := ψ (r / 2 ^ n) / ((r / 2 ^ n : ℝ) : ℂ)
theorem sl_step (r0 : 0 < r) (C0 : 0 ≤ C) (H : ∀ h k, |h| ≤ r → |k| ≤ r → ‖ψ (h + k) - ψ h - ψ k‖ ≤ C * |h| * |k|) (n : ℕ) :
    dist (sl ψ r n) (sl ψ r (n + 1)) ≤ C * r / 2 / 2 ^ n := by
  set h : ℝ := r / 2 ^ (n + 1) with hh
  have h0 : 0 < h := by positivity
  have e2 : r / 2 ^ n = h + h := by rw [hh, pow_succ]; field_simp; ring
  have hr : |h| ≤ r := by
    rw [abs_of_pos h0, hh]
    exact div_le_self r0.le (one_le_pow₀ (by norm_num))
  have a := H h h hr hr
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have e : sl ψ r n - sl ψ r (n + 1) = (ψ (h + h) - ψ h - ψ h) / (2 * h) := by
    simp only [sl]
    rw [e2, ← hh]
    push_cast
    field_simp
    ring
  rw [dist_eq_norm, e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  rw [abs_of_pos h0] at a
  simp only [Complex.norm_ofNat]
  rw [div_le_iff₀ (by positivity)]
  have e3 : C * r / 2 / 2 ^ n = C * h := by rw [hh, pow_succ]; field_simp
  rw [e3]
  have q := mul_nonneg (mul_nonneg C0 h0.le) h0.le
  have q2 : C * h * (2 * h) = 2 * (C * h * h) := by ring
  linarith
theorem near_lin (r0 : 0 < r) (C0 : 0 ≤ C) (H : ∀ h k, |h| ≤ r → |k| ≤ r → ‖ψ (h + k) - ψ h - ψ k‖ ≤ C * |h| * |k|)
    (ψ0 : ψ 0 = 0) (hc : Continuous ψ) : ∃ L : ℂ, ∀ k, 0 < k → k ≤ r → ‖ψ k - k * L‖ ≤ C * k ^ 2 := by
  have cs : CauchySeq (sl ψ r) := cauchySeq_of_le_geometric_two (C := C * r) (sl_step r0 C0 H)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨L, fun k k0 kr => ?_⟩
  have hn : Tendsto (fun n : ℕ => r / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  let m : ℕ → ℕ := fun n => ⌊k / (r / 2 ^ n)⌋₊
  have hp : ∀ n : ℕ, 0 < r / 2 ^ n := fun n => by positivity
  have le1 : ∀ n, (m n : ℝ) * (r / 2 ^ n) ≤ k := fun n =>
    (le_div_iff₀ (hp n)).1 (Nat.floor_le (by have := hp n; positivity))
  have le2 : ∀ n, k - r / 2 ^ n ≤ (m n : ℝ) * (r / 2 ^ n) := fun n => by
    have := Nat.lt_floor_add_one (k / (r / 2 ^ n))
    have := (div_lt_iff₀ (hp n)).1 this
    simp only [m]
    nlinarith
  have tm : Tendsto (fun n => (m n : ℝ) * (r / 2 ^ n)) atTop (𝓝 k) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hn) tendsto_const_nhds le2 le1
  have t1 : Tendsto (fun n => ‖ψ ((m n : ℝ) * (r / 2 ^ n)) - (((m n : ℝ) * (r / 2 ^ n) : ℝ) : ℂ) * sl ψ r n‖) atTop
      (𝓝 ‖ψ k - k * L‖) := by
    refine Tendsto.norm (((hc.tendsto k).comp tm).sub (Tendsto.mul ?_ hL))
    exact (Complex.continuous_ofReal.tendsto k).comp tm
  refine le_of_tendsto' t1 fun n => ?_
  have hq : (((r / 2 ^ n : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hp n).ne'
  have e : (((m n : ℝ) * (r / 2 ^ n) : ℝ) : ℂ) * sl ψ r n = (m n : ℂ) * ψ (r / 2 ^ n) := by
    simp only [sl]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp
  have a0 : |r / 2 ^ n| = r / 2 ^ n := abs_of_pos (hp n)
  rw [e]
  have b := nat_step C0 H ψ0 (r / 2 ^ n) (m n) (by rw [a0]; exact (le1 n).trans kr)
    (by rw [a0]; exact div_le_self r0.le (one_le_pow₀ (by norm_num)))
  rw [a0] at b
  refine b.trans (mul_le_mul_of_nonneg_left ?_ C0)
  exact pow_le_pow_left₀ (by have := hp n; positivity) (le1 n) 2
theorem deriv_of_add (r0 : 0 < r) (C0 : 0 ≤ C) (H : ∀ h k, |h| ≤ r → |k| ≤ r → ‖ψ (h + k) - ψ h - ψ k‖ ≤ C * |h| * |k|)
    (ψ0 : ψ 0 = 0) (hc : Continuous ψ) : DifferentiableAt ℝ ψ 0 := by
  obtain ⟨L, hL⟩ := near_lin r0 C0 H ψ0 hc
  have all : ∀ k, |k| ≤ r → ‖ψ k - k * L‖ ≤ 2 * C * k ^ 2 := fun k hk => by
    rcases lt_trichotomy k 0 with h | h | h
    · have a := hL (-k) (by linarith) (by rw [abs_of_neg h] at hk; exact hk)
      have b := H k (-k) hk (by rwa [abs_neg])
      rw [add_neg_cancel, ψ0, abs_neg, mul_assoc, abs_mul_abs_self] at b
      have e : ψ k - k * L = -(0 - ψ k - ψ (-k)) - (ψ (-k) - ((-k : ℝ) : ℂ) * L) := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
      have : (-k) ^ 2 = k ^ 2 := by ring
      rw [this] at a
      nlinarith [sq k]
    · subst h; simp [ψ0]
    · have := hL k h (by rwa [abs_of_pos h] at hk)
      nlinarith [sq_nonneg k]
  refine (hasDerivAt_iff_isLittleO_nhds_zero (f' := L)).2 ?_ |>.differentiableAt
  have o : (fun k : ℝ => k ^ 2) =o[𝓝 0] fun k => k := isLittleO_pow_id (by norm_num)
  refine (IsBigO.of_bound (2 * C) ?_).trans_isLittleO o
  have : ∀ᶠ k : ℝ in 𝓝 0, |k| ≤ r := by
    have := Metric.ball_mem_nhds (0 : ℝ) r0
    filter_upwards [this] with k hk
    simpa [Real.dist_eq] using (Metric.mem_ball.1 hk).le
  filter_upwards [this] with k hk
  have a := all k hk
  simp only [zero_add, ψ0, sub_zero, Complex.real_smul, norm_pow, Real.norm_eq_abs, sq_abs]
  exact a
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
theorem interp {S : Type} : ∀ (N : ℕ) (W : Submodule ℂ (S → ℂ)) [FiniteDimensional ℂ W], Module.finrank ℂ W ≤ N →
    ∃ (m : ℕ) (p : Fin m → S) (b : Fin m → S → ℂ), (∀ i, b i ∈ W) ∧ ∀ w ∈ W, ∀ k, w k = ∑ i, b i k * w (p i) := by
  intro N
  induction N with
  | zero =>
    intro W _ h
    have : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
    subst this
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun w hw k => ?_⟩
    rw [(Submodule.mem_bot ℂ).1 hw]; simp
  | succ N ih =>
    intro W _ h
    by_cases hW : ∀ w ∈ W, w = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun w hw k => ?_⟩
      rw [hW w hw]; simp
    push Not at hW
    obtain ⟨w0, h0, hne⟩ := hW
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 hne
    let w1 : S → ℂ := (w0 k0)⁻¹ • w0
    have h1 : w1 ∈ W := W.smul_mem _ h0
    have e1 : w1 k0 = 1 := by simp [w1, inv_mul_cancel₀ (show w0 k0 ≠ 0 from hk0)]
    let W' : Submodule ℂ (S → ℂ) := W ⊓ LinearMap.ker (LinearMap.proj k0)
    have lt : W' < W := lt_of_le_of_ne inf_le_left fun e => by
      have : w1 ∈ W' := e ▸ h1
      have := (Submodule.mem_inf.1 this).2
      simp [LinearMap.mem_ker, e1] at this
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le (inf_le_left : W' ≤ W)
    obtain ⟨m, p, b, hb, H⟩ := ih W' (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le h))
    have hb' : ∀ i, b i ∈ W := fun i => (Submodule.mem_inf.1 (hb i)).1
    refine ⟨m + 1, Fin.cons k0 p, Fin.cons (w1 - ∑ i, w1 (p i) • b i) b, fun i => ?_, fun w hw k => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact W.sub_mem h1 (W.sum_mem fun i _ => W.smul_mem _ (hb' i))
      · simpa using hb' i
    have m' : w - w k0 • w1 ∈ W' := Submodule.mem_inf.2 ⟨W.sub_mem hw (W.smul_mem _ h1), by
      simp [LinearMap.mem_ker, e1]⟩
    have := H _ m' k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have e : w k = w k0 * w1 k + ∑ i, b i k * (w (p i) - w k0 * w1 (p i)) := by rw [← this]; ring
    rw [e]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    have : ∀ i, b i k * (w k0 * w1 (p i)) = w1 (p i) * b i k * w k0 := fun i => by ring
    simp only [this]
    ring
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
section lin
variable {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
  {lam : (K →+* ℂ) → Multiset ℂ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
  {ν : Measure (UB K l.β)} {E : Set (UB K l.β)} (H : MinimalConstantTermHyp J F lam l ν E)
include H
theorem integrable_restrict_unipotent_translate (x : AutomorphicRepresentationsGL.GA K (Fin n)) : Integrable (fun u : UB K l.β => F (u.1.1 * x)) (ν.restrict E) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.integrable H.q (H.hyp.cont.comp
    ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
theorem phi0_linear_relation {ι : Type} (s : Finset ι) (c : ι → ℂ) (b : ι → AutomorphicRepresentationsGL.GA K (Fin n)) (d : ℂ) (b0 : AutomorphicRepresentationsGL.GA K (Fin n))
    (h : ∀ x, ∑ i ∈ s, c i * F (x * b i) = d * F (x * b0)) (a) :
    ∑ i ∈ s, c i • Phi0 l R ν E F (a * b i) = d • Phi0 l R ν E F (a * b0) := by
  have e : ∑ i ∈ s, c i • constantTermOnLevi l ν E F (a * b i) = d • constantTermOnLevi l ν E F (a * b0) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, constantTermOnLevi, cT]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (integrable_restrict_unipotent_translate H _).const_mul _]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have := h (u.1.1 * (tG (lA l y) * a))
    simpa only [mul_assoc] using this
  simp only [Phi0, ← map_smul, ← map_sum, e]
theorem Phi0_mul_right_of_mem_level (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hh : ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) (a) :
    Phi0 l R ν E F (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Phi0 l R ν E F a := by
  have := phi0_linear_relation R H ({()} : Finset Unit) (fun _ => 1) (fun _ => ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) 1 1
    (fun x => by simp [H.hyp.rinv h hh]) a
  simpa using this
theorem phi0_hecke_eigen {V : Finset (Pl K)} {c : Pl K → ℕ → ℂ} (hV : HkE V c F) (ℓ : R.B.E →L[ℂ] ℂ) :
    HkE V c fun a => ℓ (Phi0 l R ν E F a) := by
  intro v hv k hk a
  have fin := UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open (SymplecticTransfer.integralGLSubgroup_open (v := v) (ι := Fin n)) SymplecticTransfer.integralGLSubgroup_compact (UnitaryTraceFormula.tk v n k)
  have e : ∀ (φ : SimpleTraceFormula.GF K n → ℂ) x, hR v k φ x = ∑ q ∈ fin.toFinset, φ (x * UnitaryTraceFormula.inc v q.out) := fun φ x =>
    finsum_mem_eq_finite_toFinset_sum _ fin
  have me : ∀ (x : AutomorphicRepresentationsGL.GA K (Fin n)) h, x * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n)) = (x.1, x.2 * h) := fun x h =>
    Prod.ext (mul_one _) rfl
  rw [e]
  have := phi0_linear_relation R H fin.toFinset (fun _ => 1) (fun q => ((1, UnitaryTraceFormula.inc v q.out) : AutomorphicRepresentationsGL.GA K (Fin n))) (c v k) 1
    (fun x => by
      have h := hV v hv k hk x
      rw [e] at h
      simpa [me] using h) a
  have h2 := congrArg ℓ this
  simp only [one_smul, mul_one, map_sum, map_smul, smul_eq_mul, me] at h2
  exact h2
def polyEv (K : CharactersWithLocalConditions.Fld) [NumberField K] (n d : ℕ) : MvPolynomial (KX K n) ℂ →ₗ[ℂ] (ArchimedeanMaximalCompactSet K n → ℂ) where
  toFun P k := MvPolynomial.eval (fun x => (kx k.1 x : ℂ)) P
  map_add' P Q := funext fun k => by simp
  map_smul' c P := funext fun k => by simp
theorem phi0_polynomial_interpolation {d : ℕ} (hK : KTd d F) : ∃ (m : ℕ) (p : Fin m → AutomorphicRepresentationsGL.GA K (Fin n)) (P : Fin m → MvPolynomial (KX K n) ℂ),
    (∀ i, (P i).totalDegree ≤ d) ∧ ∀ k ∈ ArchimedeanMaximalCompactSet K n, ∀ a, Phi0 l R ν E F (a * k) =
      ∑ i, MvPolynomial.eval (fun x => (kx k x : ℂ)) (P i) • Phi0 l R ν E F (a * p i) := by
  let W : Submodule ℂ (ArchimedeanMaximalCompactSet K n → ℂ) := (MvPolynomial.restrictTotalDegree (KX K n) ℂ d).map (polyEv K n d)
  have : FiniteDimensional ℂ W := by
    have : Module.Finite ℂ (MvPolynomial.restrictTotalDegree (KX K n) ℂ d) := inferInstance
    exact Module.Finite.map _ _
  obtain ⟨m, p, b, hb, hI⟩ := interp (Module.finrank ℂ W) W le_rfl
  choose P hP e using fun i => (Submodule.mem_map.1 (hb i))
  refine ⟨m, fun i => (p i).1, P, fun i => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hP i), fun k hk a => ?_⟩
  have hm : ∀ x, (fun k : ArchimedeanMaximalCompactSet K n => F (x * k.1)) ∈ W := fun x => by
    obtain ⟨Q, hQ, h⟩ := hK x
    exact Submodule.mem_map.2 ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hQ, funext fun k => (h k.1 k.2).symm⟩
  have := phi0_linear_relation R H Finset.univ (fun i => b i ⟨k, hk⟩) (fun i => (p i).1) 1 k (fun x => by
    rw [one_mul]; exact (hI _ (hm x) ⟨k, hk⟩).symm) a
  rw [one_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e i]; rfl
theorem finiteDimensional_span_translates_Phi0 {d : ℕ} (hK : KTd d F) :
    FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k (Phi0 l R ν E F)) '' ArchimedeanMaximalCompactSet K n)) := by
  obtain ⟨m, p, P, -, h⟩ := phi0_polynomial_interpolation R H hK
  have hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => SymplecticTransfer.rt (p i) (Phi0 l R ν E F))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ (Set.range fun i => SymplecticTransfer.rt (p i) (Phi0 l R ν E F)))
  rintro _ ⟨k, hk, rfl⟩
  have e : SymplecticTransfer.rt k (Phi0 l R ν E F) = ∑ i, MvPolynomial.eval (fun x => (kx k x : ℂ)) (P i) • SymplecticTransfer.rt (p i) (Phi0 l R ν E F) :=
    funext fun a => by
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact h k hk a
  show SymplecticTransfer.rt k (Phi0 l R ν E F) ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
theorem phi0_kTypeDegree {d : ℕ} (hK : KTd d F) (ℓ : R.B.E →L[ℂ] ℂ) : KTd d fun a => ℓ (Phi0 l R ν E F a) := by
  obtain ⟨m, p, P, hP, h⟩ := phi0_polynomial_interpolation R H hK
  intro a
  refine ⟨∑ i, MvPolynomial.C (ℓ (Phi0 l R ν E F (a * p i))) * P i, ?_, fun k hk => ?_⟩
  · refine (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (Submodule.sum_mem _ fun i _ => ?_)
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hP i))
  · show ℓ (Phi0 l R ν E F (a * k)) = _
    rw [h k hk a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, MvPolynomial.eval_C, mul_comm]
end lin
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG ComapUnipotentRadical)
open UnitaryConverseTheorem.A (jH lA)
section avg
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem avg_deriv (q : SymplecticTransfer.IsQ Γ U ν E) {jj : H → G} (hj : Continuous jj) {e : ℝ → G} (he : Continuous e) (e0 : e 0 = 1)
    {f D : G → ℂ} (fc : Continuous f) (Dc : Continuous D)
    (hd : ∀ g t, HasDerivAt (fun s => f (g * e s)) (D (g * e t)) t) (g : G) :
    HasDerivAt (fun t => ∫ u in E, f (jj u.1 * (g * e t)) ∂ν) (∫ u in E, D (jj u.1 * g) ∂ν) 0 := by
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.fin q
  obtain ⟨Kc, hKc, hae⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q
  have cc : Continuous fun p : U × ℝ => jj p.1.1 * (g * e p.2) := by fun_prop
  obtain ⟨C, hC⟩ := (hKc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (Dc.comp cc).continuousOn
  have hi : ∀ {φ : G → ℂ}, Continuous φ → ∀ t, Integrable (fun u : U => φ (jj u.1 * (g * e t))) (ν.restrict E) := fun h t =>
    ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q (by fun_prop)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.restrict E) (bound := fun _ => C)
    (F := fun t u => f (jj u.1 * (g * e t))) (F' := fun t u => D (jj u.1 * (g * e t))) (x₀ := (0 : ℝ))
    (s := Set.Icc (-1) 1) (Icc_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (hi fc t).aestronglyMeasurable) (hi fc 0) (hi Dc 0).aestronglyMeasurable
    (hae.mono fun u hu t ht => hC (u, t) ⟨hu, ht⟩) (integrable_const _)
    (.of_forall fun u t _ => ?_)).2
  · simpa only [e0, mul_one] using this
  · have := hd (jj u.1 * g) t
    simpa only [mul_assoc] using this
end avg
section cb
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n}
abbrev SmK (φ : GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop := UnitaryConverseTheorem.A.Sm (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) φ
abbrev IsLeviRationalInvariant (l : UnitaryConverseTheorem.Lev n) (φ : GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop :=
  ∀ γ : UnitaryConverseTheorem.L1 K l, (∀ i, γ i ∈ AutomorphicRepresentationsGL.Γ1 K _) → ∀ x, φ (lA l γ * x) = φ x
abbrev IC (l : UnitaryConverseTheorem.Lev n) (φ : GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop :=
  ∀ i (c : Fin (l.m i)), (∃ b, c < b) → ∀ ν E, SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E →
    ∀ x, ∫ u in E, φ (UnitaryConverseTheorem.A.eB l _ i (jH K _ u.1) * x) ∂ν = 0
theorem leviCuspidalCondition_of_smooth_invariant (hn : 1 ≤ n) {φ : GL (Fin n) (AdeleRingProduct K) → ℂ} (hs : SmK φ) (hΓ : IsLeviRationalInvariant l φ) (h0 : IC l φ) (a) :
    UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => φ (lA l y * a) := by
  refine ⟨hs.cont.comp (UnitaryConverseTheorem.A.continuous_lA.mul continuous_const), ?_, fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := UnitaryConverseTheorem.A.decay hn hs hΓ h0 (isCompact_singleton (x := a))
    exact ⟨C, fun y => hC y a rfl⟩
  · simp only [UnitaryConverseTheorem.A.lA_update_mul, Function.update_eq_self, mul_assoc]
    rw [← UnitaryConverseTheorem.A.lA_mulSingle, hΓ _ (UnitaryConverseTheorem.A.single_all (p := fun i x => x ∈ AutomorphicRepresentationsGL.Γ1 K _) hγ fun _ => one_mem _)]
  · rintro U ⟨c, hb, e⟩
    obtain rfl := e.trans (UnitaryConverseTheorem.A.rad_eq c)
    intro ν E q g
    simp only [UnitaryConverseTheorem.A.lA_update_mul, mul_assoc]
    exact h0 i c hb ν E q _
theorem isLeviRationalInvariant_of_cb {φ : GL (Fin n) (AdeleRingProduct K) → ℂ} (hcb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => φ (lA l y * a)) : IsLeviRationalInvariant l φ := by
  intro γ hγ x
  classical
  suffices ∀ s : Finset (Fin l.β.r), φ (lA l (fun i => if i ∈ s then γ i else 1) * x) = φ x by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : (fun i => if i ∈ (∅ : Finset (Fin l.β.r)) then γ i else 1) = (1 : UnitaryConverseTheorem.L1 K l) := funext fun i => by simp
    rw [this, map_one, one_mul]
  | insert a s ha ih =>
    have e : (fun i => if i ∈ insert a s then γ i else 1) =
        Function.update (fun i => if i ∈ s then γ i else 1 : UnitaryConverseTheorem.L1 K l) a (γ a * (if a ∈ s then γ a else 1)) := by
      funext i
      by_cases h : i = a
      · subst h; simp [ha]
      · simp [h, Function.update_of_ne h]
    rw [e]
    exact (((hcb x).2.2 a _).1 (γ a) (hγ a)).trans ih
theorem condition_of_hypotheses {φ : GL (Fin n) (AdeleRingProduct K) → ℂ} (hcb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => φ (lA l y * a)) : IC l φ := by
  intro i c hb ν E q x
  have := ((hcb x).2.2 i 1).2 _ ⟨c, hb, (UnitaryConverseTheorem.A.rad_eq c).symm⟩ ν E q 1
  simp only [mul_one] at this
  have e : ∀ u : AutomorphicRepresentationsGL.G1 K (Fin (l.m i)), lA l (Function.update (1 : UnitaryConverseTheorem.L1 K l) i u) = UnitaryConverseTheorem.A.eB l _ i (jH K _ u) := fun u => by
    have := UnitaryConverseTheorem.A.lA_update_mul (l := l) (1 : UnitaryConverseTheorem.L1 K l) i u 1
    rw [mul_one] at this
    rw [this]
    have e1 : Function.update (1 : UnitaryConverseTheorem.L1 K l) i 1 = 1 := Function.update_eq_self_iff.2 rfl
    rw [e1, map_one, mul_one]
  simpa only [e] using this
end cb
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG ComapUnipotentRadical)
open UnitaryConverseTheorem.A (jH lA)
theorem shiftD {G : Type} [Group G] {e : ℝ → G} (ha : ∀ s t, e (s + t) = e s * e t) {f D : G → ℂ}
    (h : ∀ g, HasDerivAt (fun t => f (g * e t)) (D g) 0) (g : G) (t : ℝ) :
    HasDerivAt (fun s => f (g * e s)) (D (g * e t)) t := by
  have h2 : HasDerivAt (fun s => f (g * e t * e s)) (D (g * e t)) (t - t) := by
    rw [sub_self]; exact h _
  have h3 := h2.comp_sub_const t t
  have e' : (fun x => f (g * e t * e (x - t))) = fun s => f (g * e s) := by
    funext x
    rw [mul_assoc, ← ha, add_sub_cancel]
  rwa [e'] at h3
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
abbrev eX (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : GL (Fin n) (AdeleRingProduct K) :=
  jG (j (AutomorphicRepresentationsGL.matrixExpGL X t))
structure Dir (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) : Prop where
  cont : Continuous j
  cur : ∀ X, IsArchimedeanCurve (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (eX j X)
structure G0 (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β)) (E : Set (UB K l.β))
    (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop where
  hum : HUm F
  sm : ∀ a, AutomorphicRepresentationsGL.SmoothG fun g => F (a * j g)
  linv : ∀ γ a, F (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) = F a
  cb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a)
  bd : ∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M
variable {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} {l : UnitaryConverseTheorem.Lev n} {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
  {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem eX_add (X : Matrix (Fin n) (Fin n) 𝕜) (s t : ℝ) : eX j X (s + t) = eX j X s * eX j X t := by
  simp only [eX, AutomorphicRepresentationsGL.Loc.expG_add, map_mul]
theorem eX_cont (D : Dir j) (X : Matrix (Fin n) (Fin n) 𝕜) : Continuous (eX j X) :=
  isClosedEmbedding_jG.continuous.comp (D.cont.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X))
theorem G0.lie_has (H : G0 j l ν E F) (X a) :
    HasDerivAt (fun t => F (a * j (AutomorphicRepresentationsGL.matrixExpGL X t))) (AutomorphicRepresentationsGL.lieDerivativeAlong j X F a) 0 := by
  have h := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (H.sm a) X 1
  simp only [one_mul] at h
  exact h.differentiableAt.hasDerivAt
theorem G0.hasDerivAt_lieDerivative_of_g0 (H : G0 j l ν E F) (X g) :
    HasDerivAt (fun t => fG F (g * eX j X t)) (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) g) 0 := by
  have e : (fun t => fG F (g * eX j X t)) = fun t => F (tG g * j (AutomorphicRepresentationsGL.matrixExpGL X t)) := funext fun t => by
    show F _ = F _
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, tG_jG_eq_self]
  rw [e]
  exact H.lie_has X (tG g)
theorem G0.uniformModerate_lie (D : Dir j) (H : G0 j l ν E F) (X) : HUm (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) :=
  smooth_deriv_archimedeanCurve (D.cur X) H.hum (H.hasDerivAt_lieDerivative_of_g0 X)
theorem G0.smooth_lieDerivative_translate (H : G0 j l ν E F) (X a) : AutomorphicRepresentationsGL.SmoothG fun g => AutomorphicRepresentationsGL.lieDerivativeAlong j X F (a * j g) := by
  have e : (fun g => AutomorphicRepresentationsGL.lieDerivativeAlong j X F (a * j g)) = AutomorphicRepresentationsGL.Loc.lD X (fun g => F (a * j g)) := funext fun g => by
    simp only [AutomorphicRepresentationsGL.Loc.lD, AutomorphicRepresentationsGL.lieDerivativeAlong, MonoidHom.id_apply, map_mul, mul_assoc]
  rw [e]
  exact AutomorphicRepresentationsGL.Loc.smoothG_lieDerivative (H.sm a) X
theorem G0.lieD_ratG_mul (H : G0 j l ν E F) (X γ a) : AutomorphicRepresentationsGL.lieDerivativeAlong j X F (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) = AutomorphicRepresentationsGL.lieDerivativeAlong j X F a := by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc, H.linv]
theorem G0.cG_has (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X g) :
    HasDerivAt (fun t => cG ν E (fG F) (g * eX j X t)) (cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F)) g) 0 :=
  avg_deriv q (jj := jH K n) (isClosedEmbedding_jG.continuous.comp continuous_subtype_val) (eX_cont D X)
    (by simp [eX, AutomorphicRepresentationsGL.Loc.expG_zero]) H.hum.cont (H.uniformModerate_lie D X).cont
    (shiftD (eX_add X) (H.hasDerivAt_lieDerivative_of_g0 X)) g
theorem G0.cb_cG_translate (H : G0 j l ν E F) (g) : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => cG ν E (fG F) (lA l y * g) := by
  have e : constantTermOnLevi l ν E F (tG g) = fun y => cG ν E (fG F) (lA l y * g) := funext fun y => by rw [constantTermOnLevi_eq_cG, jG_tG_eq_self]
  rw [← e]
  exact H.cb _
theorem G0.isLeviRationalInvariant_constantTerm_lieD (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X) :
    IsLeviRationalInvariant l (cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F))) := by
  intro γ hγ x
  have h1 := H.cG_has D q X (lA l γ * x)
  have e : (fun t => cG ν E (fG F) (lA l γ * x * eX j X t)) = fun t => cG ν E (fG F) (x * eX j X t) := funext fun t => by
    rw [mul_assoc]
    exact isLeviRationalInvariant_of_cb H.cb_cG_translate _ hγ _
  rw [e] at h1
  exact h1.unique (H.cG_has D q X x)
theorem G0.ic_constantTerm_lieD (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X) :
    IC l (cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F))) := by
  intro i c hb ν' E' q' x
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  have : LocallyCompactSpace (ComapUnipotentRadical (jH K _) c) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (UnitaryConverseTheorem.A.hdK χ (l.m i)).isClosed_comap_radical
  have sm := smooth_constantTerm H.hum q
  have sm' := smooth_constantTerm (H.uniformModerate_lie D X) q
  have := avg_deriv q' (jj := UnitaryConverseTheorem.A.leviBlockEmbedding₂ l i) (UnitaryConverseTheorem.A.continuous_normOneBlockEmbedding i) (eX_cont D X) (by simp [eX, AutomorphicRepresentationsGL.Loc.expG_zero]) sm.cont sm'.cont
    (shiftD (eX_add X) (H.cG_has D q X)) x
  have e : (fun t => ∫ u in E', cG ν E (fG F) (UnitaryConverseTheorem.A.leviBlockEmbedding₂ l i u.1 * (x * eX j X t)) ∂ν') = fun _ => 0 := funext fun t =>
    condition_of_hypotheses H.cb_cG_translate i c hb ν' E' q' _
  rw [e] at this
  exact this.unique (hasDerivAt_const 0 0)
theorem G0.lie (hn : 1 ≤ n) (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X) :
    G0 j l ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) := by
  have sm' := smooth_constantTerm (H.uniformModerate_lie D X) q
  refine ⟨H.uniformModerate_lie D X, H.smooth_lieDerivative_translate X, H.lieD_ratG_mul X, fun a => ?_, fun Ω hΩ => ?_⟩
  · have e : constantTermOnLevi l ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) a = fun y => cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F)) (lA l y * jG a) :=
      funext fun y => constantTermOnLevi_eq_cG _ _ _ _ _ _
    rw [e]
    exact leviCuspidalCondition_of_smooth_invariant hn sm' (H.isLeviRationalInvariant_constantTerm_lieD D q X) (H.ic_constantTerm_lieD D q X) _
  · obtain ⟨C, hC⟩ := UnitaryConverseTheorem.A.decay hn sm' (H.isLeviRationalInvariant_constantTerm_lieD D q X) (H.ic_constantTerm_lieD D q X) (hΩ.image isClosedEmbedding_jG.continuous)
    exact ⟨C, fun y a ha => by rw [constantTermOnLevi_eq_cG]; exact hC y _ ⟨a, ha, rfl⟩⟩
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG ComapUnipotentRadical)
open UnitaryConverseTheorem.A (jH lA)
open EisensteinContinuation.K (IteratedDifference₅)
theorem iteratedDiff_linear_combination {α : Type} (L : List (α → α)) (c1 c2 : ℂ) (φ1 φ2 : α → ℂ) (x : α) :
    IteratedDifference₅ L (fun y => c1 * φ1 y + c2 * φ2 y) x = c1 * IteratedDifference₅ L φ1 x + c2 * IteratedDifference₅ L φ2 x := by
  induction L generalizing x with
  | nil => rfl
  | cons t L ih => simp only [IteratedDifference₅, ih]; ring
section smc
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem smooth_linear_combination {f1 f2 : GL ι (R × B) → ℂ} (h1 : UnitaryConverseTheorem.A.Sm f1) (h2 : UnitaryConverseTheorem.A.Sm f2) (c1 c2 : ℂ) :
    UnitaryConverseTheorem.A.Sm fun g => c1 * f1 g + c2 * f2 g := by
  refine ⟨(continuous_const.mul h1.cont).add (continuous_const.mul h2.cont),
    (h1.fin.and h2.fin).mono fun w h hw x => by rw [h.1 hw, h.2 hw], fun Ω₁ Ω₂ a1 a2 => ?_⟩
  obtain ⟨p1, p10, H1⟩ := h1.diff _ _ a1 a2
  obtain ⟨p2, p20, H2⟩ := h2.diff _ _ a1 a2
  refine ⟨max p1 p2, le_max_of_le_left p10, fun J => ?_⟩
  obtain ⟨C1, ε1, C10, e1, B1⟩ := H1 J
  obtain ⟨C2, ε2, C20, e2, B2⟩ := H2 J
  refine ⟨‖c1‖ * C1 + ‖c2‖ * C2, min ε1 ε2, by positivity, lt_min e1 e2, fun x hx k hk t h ht ε l b0 b1 b2 b3 => ?_⟩
  rw [iteratedDiff_linear_combination]
  have m1 := B1 x hx k hk t h ht ε l b0 (b1.trans (min_le_left _ _)) b2 b3
  have m2 := B2 x hx k hk t h ht ε l b0 (b1.trans (min_le_right _ _)) b2 b3
  have hh := ht.2.1
  have q1 : Real.exp (p1 * h) ≤ Real.exp (max p1 p2 * h) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  have q2 : Real.exp (p2 * h) ≤ Real.exp (max p1 p2 * h) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)
  have ε0 : 0 ≤ ε ^ J := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ ‖c1‖ * (C1 * ε ^ J * Real.exp (max p1 p2 * h)) :=
        mul_le_mul_of_nonneg_left (m1.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) (norm_nonneg _)
      _ = _ := by ring
  · calc _ ≤ ‖c2‖ * (C2 * ε ^ J * Real.exp (max p1 p2 * h)) :=
        mul_le_mul_of_nonneg_left (m2.trans (mul_le_mul_of_nonneg_left q2 (by positivity))) (norm_nonneg _)
      _ = _ := by ring
end smc
section cbc
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n}
theorem cb_linear_combination {f1 f2 : UnitaryConverseTheorem.L1 K l → ℂ} (h1 : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l f1) (h2 : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l f2) (c1 c2 : ℂ) :
    UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => c1 * f1 y + c2 * f2 y := by
  obtain ⟨M1, b1⟩ := h1.2.1
  obtain ⟨M2, b2⟩ := h2.2.1
  refine ⟨(continuous_const.mul h1.1).add (continuous_const.mul h2.1), ⟨‖c1‖ * M1 + ‖c2‖ * M2, fun y => ?_⟩,
    fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (b1 y) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (b2 y) (norm_nonneg _))
  · simp only [((h1.2.2 i y).1 γ hγ), ((h2.2.2 i y).1 γ hγ)]
  · rintro U ⟨c, hb, e⟩
    obtain rfl := e.trans (UnitaryConverseTheorem.A.rad_eq c)
    intro ν E q g
    obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
    have : LocallyCompactSpace (ComapUnipotentRadical (jH K _) c) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (UnitaryConverseTheorem.A.hdK χ (l.m i)).isClosed_comap_radical
    have cu : Continuous fun u : ComapUnipotentRadical (jH K (l.m i)) c => Function.update y i (u.1 * g) :=
      continuous_const.update i (continuous_subtype_val.mul continuous_const)
    have i1 : Integrable (fun u : ComapUnipotentRadical (jH K (l.m i)) c => f1 (Function.update y i (u.1 * g))) (ν.restrict E) :=
      ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q (h1.1.comp cu)
    have i2 : Integrable (fun u : ComapUnipotentRadical (jH K (l.m i)) c => f2 (Function.update y i (u.1 * g))) (ν.restrict E) :=
      ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q (h2.1.comp cu)
    have z1 := (h1.2.2 i y).2 _ ⟨c, hb, (UnitaryConverseTheorem.A.rad_eq c).symm⟩ ν E q g
    have z2 := (h2.2.2 i y).2 _ ⟨c, hb, (UnitaryConverseTheorem.A.rad_eq c).symm⟩ ν E q g
    show ∫ u in E, (c1 * f1 (Function.update y i (u.1 * g)) + c2 * f2 (Function.update y i (u.1 * g))) ∂ν = 0
    rw [integral_add (i1.const_mul c1) (i2.const_mul c2), integral_const_mul, integral_const_mul, z1, z2]
    simp
end cbc
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} {l : UnitaryConverseTheorem.Lev n} {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
  {F F1 F2 F3 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem G0.fc (H : G0 j l ν E F) : Continuous F := by
  have := H.hum.cont.comp isClosedEmbedding_jG.continuous
  exact this
theorem constantTermOnLevi_linear_combination (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (H1 : G0 j l ν E F1) (H2 : G0 j l ν E F2) {c1 c2 : ℂ}
    (h : ∀ a, F3 a = c1 * F1 a + c2 * F2 a) (a y) :
    constantTermOnLevi l ν E F3 a y = c1 * constantTermOnLevi l ν E F1 a y + c2 * constantTermOnLevi l ν E F2 a y := by
  have i : ∀ {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}, Continuous F → ∀ x, Integrable (fun u : UB K l.β => F (u.1.1 * x)) (ν.restrict E) :=
    fun hF x => ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q (hF.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
  simp only [constantTermOnLevi, cT, h]
  rw [integral_add ((i H1.fc _).const_mul _) ((i H2.fc _).const_mul _), integral_const_mul, integral_const_mul]
theorem G0.comb (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (H1 : G0 j l ν E F1) (H2 : G0 j l ν E F2) {c1 c2 : ℂ}
    (h : ∀ a, F3 a = c1 * F1 a + c2 * F2 a) : G0 j l ν E F3 := by
  have e : F3 = fun a => c1 * F1 a + c2 * F2 a := funext h
  have eT : ∀ a, constantTermOnLevi l ν E F3 a = fun y => c1 * constantTermOnLevi l ν E F1 a y + c2 * constantTermOnLevi l ν E F2 a y := fun a =>
    funext fun y => constantTermOnLevi_linear_combination q H1 H2 h a y
  refine ⟨?_, fun a => ?_, fun γ a => ?_, fun a => ?_, fun Ω hΩ => ?_⟩
  · subst e
    exact smooth_linear_combination H1.hum H2.hum c1 c2
  · subst e
    exact AutomorphicRepresentationsGL.Loc.smoothG_add₂ (AutomorphicRepresentationsGL.Loc.smoothG_smul c1 (H1.sm a)) (AutomorphicRepresentationsGL.Loc.smoothG_smul c2 (H2.sm a))
  · rw [h, h, H1.linv, H2.linv]
  · rw [eT]
    exact cb_linear_combination (H1.cb a) (H2.cb a) c1 c2
  · obtain ⟨M1, b1⟩ := H1.bd Ω hΩ
    obtain ⟨M2, b2⟩ := H2.bd Ω hΩ
    refine ⟨‖c1‖ * M1 + ‖c2‖ * M2, fun y a ha => ?_⟩
    rw [eT]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (b1 y a ha) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (b2 y a ha) (norm_nonneg _))
variable {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
theorem phi_comb (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (H1 : G0 j l ν E F1) (H2 : G0 j l ν E F2) {c1 c2 : ℂ}
    (h : ∀ a, F3 a = c1 * F1 a + c2 * F2 a) (a) :
    Phi0 l R ν E F3 a = c1 • Phi0 l R ν E F1 a + c2 • Phi0 l R ν E F2 a := by
  have e : constantTermOnLevi l ν E F3 a = c1 • constantTermOnLevi l ν E F1 a + c2 • constantTermOnLevi l ν E F2 a := funext fun y => constantTermOnLevi_linear_combination q H1 H2 h a y
  simp only [Phi0, e, map_add, map_smul]
theorem G0.phi_cont (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) : Continuous (Phi0 l R ν E F) := by
  have sm := smooth_constantTerm (f := fG F) H.hum q
  have := UnitaryConverseTheorem.A.firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have : FirstCountableTopology (AutomorphicRepresentationsGL.GA K (Fin n)) := UnitaryConverseTheorem.A.hG.isEmbedding.firstCountableTopology
  have : SequentialSpace (AutomorphicRepresentationsGL.GA K (Fin n)) := FrechetUrysohnSpace.to_sequentialSpace
  refine SeqContinuous.continuous fun x a hx => ?_
  obtain ⟨C, hC⟩ := H.bd _ hx.isCompact_insert_range
  refine R.dct _ _ C (fun k => H.cb (x k)) (H.cb a) (fun k y => hC y _ (Or.inr ⟨k, rfl⟩)) fun y => ?_
  simp only [constantTermOnLevi_eq_cG]
  exact (sm.cont.tendsto _).comp (((isClosedEmbedding_jG.continuous.tendsto _).comp hx).const_mul _)
theorem G0.phi_der (hn : 1 ≤ n) (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E)
    (ℓ : R.B.E →L[ℂ] ℂ) (X a) :
    HasDerivAt (fun t => ℓ (Phi0 l R ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X t)))) (ℓ (Phi0 l R ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) a)) 0 := by
  have H' := H.lie hn D q X
  have e0 : eX j X 0 = 1 := by simp [eX, AutomorphicRepresentationsGL.Loc.expG_zero]
  have cΩ : IsCompact ((fun t => a * j (AutomorphicRepresentationsGL.matrixExpGL X t)) '' Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image (continuous_const.mul (D.cont.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X)))
  obtain ⟨M, hM⟩ := H'.bd _ cΩ
  have ct : ∀ y s, constantTermOnLevi l ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X s)) y = cG ν E (fG F) (lA l y * jG a * eX j X s) := fun y s => by
    rw [constantTermOnLevi_eq_cG, map_mul jG, mul_assoc]
  have key : ∀ y (t : ℝ), |t| ≤ 1 → ‖constantTermOnLevi l ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X t)) y - constantTermOnLevi l ν E F a y‖ ≤ M * |t| := fun y t ht => by
    have hd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => cG ν E (fG F) (lA l y * jG a * eX j X s))
        (cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F)) (lA l y * jG a * eX j X s)) (Set.Icc (-1) 1) s := fun s _ =>
      (shiftD (eX_add X) (H.cG_has D q X) _ s).hasDerivWithinAt
    have hb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖cG ν E (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F)) (lA l y * jG a * eX j X s)‖ ≤ M := fun s hs => by
      have := hM y _ ⟨s, hs, rfl⟩
      rwa [constantTermOnLevi_eq_cG, map_mul jG, ← mul_assoc] at this
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (x := 0) (y := t)
      ⟨by norm_num, by norm_num⟩ (abs_le.1 ht)
    simp only [e0, mul_one, sub_zero, Real.norm_eq_abs] at this
    rw [ct, constantTermOnLevi_eq_cG]
    exact this
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_of_seq_tendsto fun τ hτ => ?_
  have ev1 : ∀ᶠ k in atTop, τ k ≠ 0 := hτ.eventually self_mem_nhdsWithin
  have ev2 : ∀ᶠ k in atTop, |τ k| ≤ 1 := (tendsto_nhds_of_tendsto_nhdsWithin hτ).eventually
    (by filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht using abs_le.2 ht)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and ev2)
  rw [← tendsto_add_atTop_iff_nat N]
  let c : ℕ → ℂ := fun k => ((τ (k + N) : ℝ) : ℂ)⁻¹
  let f : ℕ → UnitaryConverseTheorem.L1 K l → ℂ := fun k y => c k * constantTermOnLevi l ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X (τ (k + N)))) y + (-c k) * constantTermOnLevi l ν E F a y
  have lim := R.dct f (constantTermOnLevi l ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) a) M (fun k => cb_linear_combination (H.cb _) (H.cb _) _ _) (H'.cb a) (fun k y => ?_) (fun y => ?_)
  · have := (ℓ.continuous.tendsto _).comp lim
    refine this.congr fun k => ?_
    have e : R.pr (f k) = c k • Phi0 l R ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X (τ (k + N)))) + (-c k) • Phi0 l R ν E F a := by
      have : f k = c k • constantTermOnLevi l ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X (τ (k + N)))) + (-c k) • constantTermOnLevi l ν E F a := rfl
      rw [this, map_add, map_smul, map_smul]
      rfl
    simp only [Function.comp, e, map_add, map_smul, zero_add, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv, c]
    ring
  · obtain ⟨h1, h2⟩ := hN (k + N) (Nat.le_add_left _ _)
    have e : f k y = c k * (constantTermOnLevi l ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X (τ (k + N)))) y - constantTermOnLevi l ν E F a y) := by
      simp only [f]; ring
    have p : 0 < |τ (k + N)| := abs_pos.2 h1
    rw [e, norm_mul]
    have n : ‖c k‖ = |τ (k + N)|⁻¹ := by simp [c]
    rw [n]
    calc _ ≤ |τ (k + N)|⁻¹ * (M * |τ (k + N)|) := mul_le_mul_of_nonneg_left (key y _ h2) (by positivity)
      _ = M := by field_simp
  · have T := (H.cG_has D q X (lA l y * jG a)).tendsto_slope_zero
    simp only [zero_add, e0, mul_one] at T
    have T2 := T.comp ((tendsto_add_atTop_iff_nat N).2 hτ)
    rw [constantTermOnLevi_eq_cG]
    refine T2.congr fun k => ?_
    simp only [Function.comp, f, c, ct, constantTermOnLevi_eq_cG, Complex.real_smul, Complex.ofReal_inv]
    ring
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG ComapUnipotentRadical)
open UnitaryConverseTheorem.A (jH lA)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} {l : UnitaryConverseTheorem.Lev n} {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
  {F F1 F2 F3 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem G0.lieD_add (H : G0 j l ν E F) (X Y a) : AutomorphicRepresentationsGL.lieDerivativeAlong j (X + Y) F a = AutomorphicRepresentationsGL.lieDerivativeAlong j X F a + AutomorphicRepresentationsGL.lieDerivativeAlong j Y F a := by
  rw [TwistedTraceFormula.S.C.lieD_eq_lD_at_one, TwistedTraceFormula.S.C.lieD_eq_lD_at_one, TwistedTraceFormula.S.C.lieD_eq_lD_at_one]
  exact congrFun (map_add (AutomorphicRepresentationsGL.Loc.lX (H.sm a)) X Y) 1
theorem G0.lieD_smul (H : G0 j l ν E F) (c : ℝ) (X a) : AutomorphicRepresentationsGL.lieDerivativeAlong j (c • X) F a = (c : ℂ) * AutomorphicRepresentationsGL.lieDerivativeAlong j X F a := by
  rw [TwistedTraceFormula.S.C.lieD_eq_lD_at_one, TwistedTraceFormula.S.C.lieD_eq_lD_at_one]
  have := congrFun (map_smul (AutomorphicRepresentationsGL.Loc.lX (H.sm a)) c X) 1
  rw [Pi.smul_apply, Complex.real_smul] at this
  exact this
variable {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
theorem G0.phi_smooth (hn : 1 ≤ n) (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E)
    (ℓ : R.B.E →L[ℂ] ℂ) (a) : AutomorphicRepresentationsGL.SmoothG fun g => ℓ (Phi0 l R ν E F (a * j g)) := by
  let u : {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} → GL (Fin n) 𝕜 → ℂ := fun α g => ℓ (Phi0 l R ν E α.1 (a * j g))
  let d : {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} → (Fin n → Fin n → 𝕜) → {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} :=
    fun α Y => ⟨AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of Y) α.1, α.2.lie hn D q _⟩
  have L : LF u d := by
   refine ⟨fun α => ℓ.continuous.comp ((α.2.phi_cont R q).comp (continuous_const.mul D.cont)), ?_, ?_, ?_⟩
   · intro α Y g
     have := α.2.phi_der R hn D q ℓ (Matrix.of Y) (a * j g)
     simpa only [u, d, map_mul, mul_assoc] using this
   · intro α Y Y' g
     have e := phi_comb (F3 := AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of (Y + Y')) α.1) R q (α.2.lie hn D q (Matrix.of Y)) (α.2.lie hn D q (Matrix.of Y'))
      (c1 := 1) (c2 := 1) (fun x => by
        rw [one_mul, one_mul]
        exact α.2.lieD_add _ _ x) (a * j g)
     simp only [u, d, e, one_smul, map_add]
   · intro α c Y g
     have e := phi_comb (F3 := AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of (c • Y)) α.1) R q (α.2.lie hn D q (Matrix.of Y)) (α.2.lie hn D q (Matrix.of Y))
      (c1 := (c : ℂ)) (c2 := 0) (fun x => by
        rw [zero_mul, add_zero]
        exact α.2.lieD_smul _ _ x) (a * j g)
     simp only [u, d, e, zero_smul, add_zero, map_smul, smul_eq_mul]
  exact L.smooth ⟨F, H⟩
def FunctionalTransform (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (UB K l.β)) (E : Set (UB K l.β))
    (ℓ : R.B.E →L[ℂ] ℂ) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := fun a => ℓ (Phi0 l R ν E F a)
variable {R} {ℓ : R.B.E →L[ℂ] ℂ}
theorem T_lie (hn : 1 ≤ n) (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (FunctionalTransform l R ν E ℓ F) = FunctionalTransform l R ν E ℓ (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) :=
  funext fun a => (H.phi_der R hn D q ℓ X a).deriv
theorem T_comb (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (H1 : G0 j l ν E F1) (H2 : G0 j l ν E F2) {c1 c2 : ℂ}
    (h : ∀ a, F3 a = c1 * F1 a + c2 * F2 a) : FunctionalTransform l R ν E ℓ F3 = c1 • FunctionalTransform l R ν E ℓ F1 + c2 • FunctionalTransform l R ν E ℓ F2 :=
  funext fun a => by
    simp only [FunctionalTransform, phi_comb R q H1 H2 h a, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
theorem G0.sum (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {ι : Type} (s : Finset ι) (Fc : ι → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)
    (H0 : G0 j l ν E F) (h : ∀ c ∈ s, G0 j l ν E (Fc c)) :
    G0 j l ν E (∑ c ∈ s, Fc c) ∧ FunctionalTransform l R ν E ℓ (∑ c ∈ s, Fc c) = ∑ c ∈ s, FunctionalTransform l R ν E ℓ (Fc c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : ∀ a, (0 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) a = 0 * F a + 0 * F a := fun a => by simp
    simp only [Finset.sum_empty]
    refine ⟨H0.comb q H0 z, ?_⟩
    rw [T_comb q H0 H0 z]
    simp
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
    have z : ∀ x, (∑ c ∈ insert a s, Fc c) x = 1 * Fc a x + 1 * (∑ c ∈ s, Fc c) x := fun x => by
      rw [Finset.sum_insert ha]; simp
    have Ha := h a (Finset.mem_insert_self _ _)
    refine ⟨Ha.comb q i1 z, ?_⟩
    rw [T_comb q Ha i1 z, Finset.sum_insert ha, i2]
    simp
def CommutesWithFunctionalTransform (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)) (ℓ : R.B.E →L[ℂ] ℂ)
    (Eo : Fin n → Fin n → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)) : Prop :=
  ∀ a b F', G0 j l ν E F' → G0 j l ν E (Eo a b F') ∧ FunctionalTransform l R ν E ℓ (Eo a b F') = Eo a b (FunctionalTransform l R ν E ℓ F')
theorem functionalTransform_operatorMatrixPow (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {Eo} (hE : CommutesWithFunctionalTransform j R ν E ℓ Eo) (H : G0 j l ν E F) (m : ℕ) :
    ∀ a b, G0 j l ν E (pw Eo m a b F) ∧ FunctionalTransform l R ν E ℓ (pw Eo m a b F) = pw Eo m a b (FunctionalTransform l R ν E ℓ F) := by
  induction m with
  | zero =>
    intro a b
    simp only [pw]
    by_cases h : a = b
    · rw [if_pos h, if_pos h]; exact ⟨H, rfl⟩
    · simp only [if_neg h]
      have S := G0.sum (R := R) (ℓ := ℓ) q (∅ : Finset (Fin n)) (fun _ => F) H (by simp)
      simpa using S
  | succ m ih =>
    intro a b
    simp only [pw]
    have S := G0.sum (R := R) (ℓ := ℓ) q Finset.univ (fun c => Eo a c (pw Eo m c b F)) H fun c _ => (hE a c _ (ih c b).1).1
    exact ⟨S.1, S.2.trans (Finset.sum_congr rfl fun c _ => by rw [(hE a c _ (ih c b).1).2, (ih c b).2])⟩
theorem gelfandTrace_constantTerm (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {Eo} (hE : CommutesWithFunctionalTransform j R ν E ℓ Eo) (H : G0 j l ν E F) (m : ℕ) {c : ℂ}
    (h : gelfandInvariantTrace Eo m F = c • F) : gelfandInvariantTrace Eo m (FunctionalTransform l R ν E ℓ F) = c • FunctionalTransform l R ν E ℓ F := by
  have S := G0.sum (R := R) (ℓ := ℓ) q Finset.univ (fun a => pw Eo m a a F) H fun a _ => (functionalTransform_operatorMatrixPow q hE H m a a).1
  have z : ∀ a, (c • F) a = c * F a + 0 * F a := fun a => by simp
  calc gelfandInvariantTrace Eo m (FunctionalTransform l R ν E ℓ F) = ∑ a, pw Eo m a a (FunctionalTransform l R ν E ℓ F) := rfl
    _ = ∑ a, FunctionalTransform l R ν E ℓ (pw Eo m a a F) := Finset.sum_congr rfl fun a _ => (functionalTransform_operatorMatrixPow q hE H m a a).2.symm
    _ = FunctionalTransform l R ν E ℓ (gelfandInvariantTrace Eo m F) := S.2.symm
    _ = FunctionalTransform l R ν E ℓ (c • F) := by rw [h]
    _ = _ := by rw [T_comb q H H z]; simp
theorem good_R (hn : 1 ≤ n) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (D : Dir j) : CommutesWithFunctionalTransform j R ν E ℓ (eR j) :=
  fun a b F' H => ⟨H.lie hn D q _, (T_lie hn D H q _).symm⟩
theorem good_H {j : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n)} (hn : 1 ≤ n) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E)
    (D : Dir j) (s : ℂ) : CommutesWithFunctionalTransform j R ν E ℓ (eH s j) := fun a b F' H => by
  have HX := H.lie hn D q (Matrix.single a b 1)
  have HY := H.lie hn D q (Complex.I • Matrix.single a b 1)
  have z : ∀ x, eH s j a b F' x = (1 / 2 : ℂ) * AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.single a b 1) F' x +
      ((1 / 2 : ℂ) * s) * AutomorphicRepresentationsGL.lieDerivativeAlong j (Complex.I • Matrix.single a b 1) F' x := fun x => by
    simp only [eH, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  refine ⟨HX.comb q HY z, ?_⟩
  rw [T_comb q HX HY z]
  funext x
  simp only [eH, T_lie hn D H q, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
theorem gelfand_eigenvalues_constantTerm (hn : 1 ≤ n) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E)
    (dR : ∀ w, Dir (AutomorphicRepresentationsGL.jR (K := K) (ι := Fin n) w)) (dC : ∀ w, Dir (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin n) w))
    (hR : ∀ w, G0 (AutomorphicRepresentationsGL.jR w) l ν E F) (hC : ∀ w, G0 (AutomorphicRepresentationsGL.jC w) l ν E F) {τ : K →+* ℂ} {lam : Multiset ℂ} (hE : HasGelfandEigenvalues F τ lam) :
    HasGelfandEigenvalues (FunctionalTransform l R ν E ℓ F) τ lam := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [HasGelfandEigenvalues, dif_pos h] at hE ⊢
    intro m
    obtain ⟨e, u, h1, f, h2, h3, c, h4, h5⟩ := hE m
    exact ⟨e, u, h1, f, h2, h3, c, h4, gelfandTrace_constantTerm q (good_R hn q (dR _)) (hR _) m h5⟩
  · rw [HasGelfandEigenvalues, dif_neg h] at hE ⊢
    intro m
    obtain ⟨a, h1, f, h2, h3, c, h4, h5⟩ := hE m
    exact ⟨a, h1, f, h2, h3, c, h4, gelfandTrace_constantTerm q (good_H hn q (dC _) _) (hC _) m h5⟩
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG ComapUnipotentRadical matL d1 dL pF)
open AutomorphicRepresentationsGL.Loc (ent)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem curve_property_of_finitePart {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} (hF : ∀ g, pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) = 1)
    (hd : ∀ g, d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) ≤ ‖ent g - ent (1 : GL (Fin n) 𝕜)‖) (X) :
    IsArchimedeanCurve (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (eX j X) := by
  refine ⟨by simp [eX, AutomorphicRepresentationsGL.Loc.expG_zero], fun t => hF _, ?_⟩
  have hb : HasDerivAt (fun t => ent (AutomorphicRepresentationsGL.matrixExpGL X t)) (fun a b => ((1 : GL (Fin n) 𝕜).val * X) a b) 0 := by
    simpa using AutomorphicRepresentationsGL.Loc.ent_deriv (1 : GL (Fin n) 𝕜) X
  obtain ⟨c, hc⟩ := hb.isBigO_sub.bound
  have hc' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hc
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (hc.and hc')
  refine ⟨max c 0 + 1, ε / 2, by positivity, by positivity, fun t ht => ?_⟩
  have hlt : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero]; linarith
  obtain ⟨h1, h2⟩ := hε hlt
  simp only [AutomorphicRepresentationsGL.Loc.expG_zero, sub_zero, norm_neg, Real.norm_eq_abs] at h1 h2
  have cc : c * |t| ≤ (max c 0 + 1) * |t| :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left c 0]) (abs_nonneg t)
  refine max_le ((hd _).trans (h1.trans cc)) ?_
  have e : (eX j X t)⁻¹ = jG (j (AutomorphicRepresentationsGL.matrixExpGL X (-t))) := by
    simp only [eX, AutomorphicRepresentationsGL.Loc.expG_neg, map_inv]
  rw [e]
  exact (hd _).trans (h2.trans cc)
theorem continuous_realPlace_inclusion (w : AutomorphicRepresentationsGL.RP K) : Continuous (AutomorphicRepresentationsGL.jR (K := K) (ι := Fin n) w) := by
  refine ((continuous_pi fun w' => ?_).prodMk continuous_const).prodMk continuous_const
  by_cases e : w' = w
  · subst e; simpa using continuous_id'
  · simpa [e] using continuous_const
theorem continuous_complexPlace_inclusion (w : AutomorphicRepresentationsGL.CP K) : Continuous (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin n) w) := by
  classical
  refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
  by_cases e : w' = w
  · subst e; simpa using continuous_id'
  · simpa [e] using continuous_const
theorem dir_R (w : AutomorphicRepresentationsGL.RP K) : Dir (AutomorphicRepresentationsGL.jR (K := K) (ι := Fin n) w) := by
  refine ⟨continuous_realPlace_inclusion w, curve_property_of_finitePart (fun g => Units.ext (Matrix.ext fun a b => rfl)) (fun g => ?_)⟩
  rw [d1, ← map_one jG]
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun a => pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun b => ?_
  have e1 := (norm_le_pi_norm ((ent g - ent (1 : GL (Fin n) ℝ)) a) b).trans (norm_le_pi_norm (ent g - ent (1 : GL (Fin n) ℝ)) a)
  refine max_le (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_) (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_)
  · classical
    show ‖((Pi.mulSingle w g : AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) v).val a b - (1 : GL (Fin n) ℝ).val a b‖ ≤ _
    by_cases h : v = w
    · subst h; rw [Pi.mulSingle_eq_same]; exact e1
    · rw [Pi.mulSingle_eq_of_ne h]; simp
  · show ‖(1 : GL (Fin n) ℂ).val a b - (1 : GL (Fin n) ℂ).val a b‖ ≤ _
    simp
theorem dir_C (w : AutomorphicRepresentationsGL.CP K) : Dir (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin n) w) := by
  refine ⟨continuous_complexPlace_inclusion w, curve_property_of_finitePart (fun g => Units.ext (Matrix.ext fun a b => rfl)) (fun g => ?_)⟩
  rw [d1, ← map_one jG]
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun a => pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun b => ?_
  have e1 := (norm_le_pi_norm ((ent g - ent (1 : GL (Fin n) ℂ)) a) b).trans (norm_le_pi_norm (ent g - ent (1 : GL (Fin n) ℂ)) a)
  refine max_le (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_) (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_)
  · show ‖(1 : GL (Fin n) ℝ).val a b - (1 : GL (Fin n) ℝ).val a b‖ ≤ _
    simp
  · classical
    show ‖((Pi.mulSingle w g : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) v).val a b - (1 : GL (Fin n) ℂ).val a b‖ ≤ _
    by_cases h : v = w
    · subst h; rw [Pi.mulSingle_eq_same]; exact e1
    · rw [Pi.mulSingle_eq_of_ne h]; simp
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
theorem constantTermEquivariant_holds : ConstantTermEquivariant := fun K _ n J F lam l ρ R ν E H hcb hb =>
  ⟨BlockUnipotentRadical.continuous_phi0 R H hcb hb, fun y p a h => BlockUnipotentRadical.phi0_mul_of_inQA R H hcb y p a h⟩
theorem constantTermInheritsProperties_holds : ConstantTermInheritsProperties := fun K _ n J V F lam c d l ρ R ν E H hV hK hk hcb hb => by
  have hR : ∀ w, BlockUnipotentRadical.G0 (AutomorphicRepresentationsGL.jR w) l ν E F := fun w => ⟨H.hum, H.hyp.smR w, H.hyp.linv, hcb, hb⟩
  have hC : ∀ w, BlockUnipotentRadical.G0 (AutomorphicRepresentationsGL.jC w) l ν E F := fun w => ⟨H.hum, H.hyp.smC w, H.hyp.linv, hcb, hb⟩
  refine ⟨⟨fun h hh a => BlockUnipotentRadical.Phi0_mul_right_of_mem_level R H h hh a, fun ℓ => BlockUnipotentRadical.phi0_hecke_eigen R H hk ℓ,
    fun τ ℓ => BlockUnipotentRadical.gelfand_eigenvalues_constantTerm (R := R) (ℓ := ℓ) H.n1 H.q BlockUnipotentRadical.dir_R BlockUnipotentRadical.dir_C hR hC (H.eig τ),
    BlockUnipotentRadical.finiteDimensional_span_translates_Phi0 R H hK, fun w a ℓ => (hR w).phi_smooth R H.n1 (BlockUnipotentRadical.dir_R w) H.q ℓ a,
    fun w a ℓ => (hC w).phi_smooth R H.n1 (BlockUnipotentRadical.dir_C w) H.q ℓ a⟩, fun ℓ => BlockUnipotentRadical.phi0_kTypeDegree R H hK ℓ⟩
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix Filter Topology Asymptotics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG matL d1 dL pF)
open AutomorphicRepresentationsGL.Loc (ent)
open AutomorphicRepresentationsGL (matrixExpGL)
open EisensteinContinuation.K (IteratedDifference₅)
open BlockUnipotentRadical (eX eX_add eX_cont Dir IsArchimedeanCurve mixed sm sz_one fG)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem fG_mul (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (a b : AutomorphicRepresentationsGL.GA K (Fin n)) : fG F (jG a * jG b) = F (a * b) := by
  show F _ = F _
  rw [UnitaryConverseTheorem.A.toGLAdeles_mul, tG_jG_eq_self, tG_jG_eq_self]
theorem two_bd (hF : HUm F) (b : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ C ε0 : ℝ, 0 ≤ C ∧ 0 < ε0 ∧ ∀ (ε σ : ℝ) (y z : GL (Fin n) (AdeleRingProduct K)),
    0 < σ → σ ≤ ε → ε ≤ ε0 → pF y = 1 → pF z = 1 → dL y ≤ ε → dL z ≤ σ →
    ‖(fG F (jG b * y * z) - fG F (jG b * y)) - (fG F (jG b * z) - fG F (jG b))‖ ≤ C * ε * σ := by
  have hF' : UnitaryConverseTheorem.A.Sm (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (fG F) := hF
  obtain ⟨p, p0, H⟩ := mixed hF' (isCompact_singleton (x := jG b)) (isCompact_singleton (x := 1))
  obtain ⟨C, ε0, C0, e0, H⟩ := H 1
  refine ⟨C, ε0, C0, e0, fun ε σ y z a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  have := H (jG b) rfl 1 rfl 1 0 sz_one ε σ [y] z a1 a2 a3 a5 a7 rfl (by simpa using ⟨a4, a6⟩)
  simpa [IteratedDifference₅, mul_assoc] using this
theorem one_bd (hF : HUm F) {Ω : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) : ∃ C ε0 : ℝ, 0 ≤ C ∧ 0 < ε0 ∧
    ∀ x ∈ Ω, ∀ (σ : ℝ) (z : GL (Fin n) (AdeleRingProduct K)), 0 < σ → σ ≤ ε0 → pF z = 1 → dL z ≤ σ →
      ‖fG F (x * z) - fG F x‖ ≤ C * σ := by
  have hF' : UnitaryConverseTheorem.A.Sm (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (fG F) := hF
  obtain ⟨p, p0, H⟩ := mixed hF' hΩ (isCompact_singleton (x := 1))
  obtain ⟨C, ε0, C0, e0, H⟩ := H 0
  refine ⟨C, ε0, C0, e0, fun x hx σ z a1 a2 a3 a4 => ?_⟩
  have := H x hx 1 rfl 1 0 sz_one σ σ [] z a1 le_rfl a2 a3 a4 rfl (by simp)
  simpa [IteratedDifference₅] using this
variable {j : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n)}
theorem differentiableAt_along_expG (D : Dir j) (hF : HUm F) (b : AutomorphicRepresentationsGL.GA K (Fin n)) (X : Matrix (Fin n) (Fin n) ℂ) :
    DifferentiableAt ℝ (fun t => F (b * j (matrixExpGL X t))) 0 := by
  obtain ⟨C, ε0, C0, e0, H⟩ := two_bd hF b
  obtain ⟨c, r, c0, r0, hc⟩ := (D.cur X).small
  have ez : eX j X 0 = 1 := (D.cur X).zero
  set ψ : ℝ → ℂ := fun t => fG F (jG b * eX j X t) - fG F (jG b) with hψ
  have aux : ∀ h k, |h| ≤ min r (ε0 / c) → |k| ≤ |h| → k ≠ 0 → ‖ψ (h + k) - ψ h - ψ k‖ ≤ C * c ^ 2 * |h| * |k| := by
    intro h k h1 h2 h3
    have hr := h1.trans (min_le_left _ _)
    have he : c * |h| ≤ ε0 := by
      have := h1.trans (min_le_right _ _)
      rw [le_div_iff₀ c0] at this
      linarith
    have k0 : 0 < |k| := abs_pos.2 h3
    have a := H (c * |h|) (c * |k|) (eX j X h) (eX j X k) (by positivity) (mul_le_mul_of_nonneg_left h2 c0.le) he
      ((D.cur X).fin h) ((D.cur X).fin k) (hc h hr) (hc k (h2.trans hr))
    have e : ψ (h + k) - ψ h - ψ k = (fG F (jG b * eX j X h * eX j X k) - fG F (jG b * eX j X h)) -
        (fG F (jG b * eX j X k) - fG F (jG b)) := by
      simp only [hψ, eX_add, mul_assoc]
      ring
    rw [e]
    refine a.trans (le_of_eq ?_)
    ring
  have ψ0 : ψ 0 = 0 := by simp [hψ, ez]
  have hd : DifferentiableAt ℝ ψ 0 := by
    refine deriv_of_add (r := min r (ε0 / c)) (C := C * c ^ 2) (lt_min r0 (by positivity)) (by positivity) (fun h k h1 h2 => ?_) ψ0 ?_
    · by_cases k0 : k = 0
      · subst k0; simp [ψ0]
      by_cases h0 : h = 0
      · subst h0; simp [ψ0]
      rcases le_total |k| |h| with q | q
      · exact aux h k h1 q k0
      · have := aux k h h2 q h0
        rw [add_comm k h] at this
        rw [show ψ (h + k) - ψ h - ψ k = ψ (h + k) - ψ k - ψ h by ring, mul_assoc, mul_comm |h|, ← mul_assoc]
        exact this
    · exact (hF.cont.comp (continuous_const.mul (eX_cont D X))).sub continuous_const
  have e : (fun t => F (b * j (matrixExpGL X t))) = fun t => ψ t + fG F (jG b) := by
    funext t
    simp only [hψ, sub_add_cancel]
    exact (fG_mul F b _).symm
  rw [e]
  exact hd.add (differentiableAt_const _)
theorem lie_has (D : Dir j) (hF : HUm F) (X : Matrix (Fin n) (Fin n) ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) :
    HasDerivAt (fun t => F (a * j (matrixExpGL X t))) (AutomorphicRepresentationsGL.lieDerivativeAlong j X F a) 0 := (differentiableAt_along_expG D hF a X).hasDerivAt
theorem hasDerivAt_lieDerivative_complex (D : Dir j) (hF : HUm F) (X : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) (AdeleRingProduct K)) :
    HasDerivAt (fun t => fG F (g * eX j X t)) (fG (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) g) 0 := by
  have e : (fun t => fG F (g * eX j X t)) = fun t => F (tG g * j (matrixExpGL X t)) := funext fun t => by
    show F _ = F _
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, tG_jG_eq_self]
  rw [e]
  exact lie_has D hF X (tG g)
theorem uniformModerate_lie (D : Dir j) (hF : HUm F) (X : Matrix (Fin n) (Fin n) ℂ) : HUm (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) :=
  BlockUnipotentRadical.smooth_deriv_archimedeanCurve (D.cur X) hF (hasDerivAt_lieDerivative_complex D hF X)
theorem expG_smul (c : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : matrixExpGL ((c : ℂ) • X) t = matrixExpGL X (c * t) :=
  Units.ext (by
    rw [AutomorphicRepresentationsGL.Loc.expG_val, AutomorphicRepresentationsGL.Loc.expG_val, smul_smul]
    congr 2
    simp [mul_comm])
theorem lie_smul (D : Dir j) (hF : HUm F) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j ((c : ℂ) • X) F a = (c : ℂ) * AutomorphicRepresentationsGL.lieDerivativeAlong j X F a := by
  have h : HasDerivAt (fun t => F (a * j (matrixExpGL X t))) (AutomorphicRepresentationsGL.lieDerivativeAlong j X F a) (c * 0) := by
    rw [mul_zero]; exact lie_has D hF X a
  have h2 := h.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have e : (fun t : ℝ => F (a * j (matrixExpGL ((c : ℂ) • X) t))) = (fun t => F (a * j (matrixExpGL X t))) ∘ HMul.hMul c := by
    funext t
    show F (a * j (matrixExpGL ((c : ℂ) • X) t)) = F (a * j (matrixExpGL X (c * t)))
    rw [expG_smul]
  show deriv (fun t : ℝ => F (a * j (matrixExpGL ((c : ℂ) • X) t))) 0 = _
  rw [e, h2.deriv]
  simp
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open NumberField Matrix Filter Topology Asymptotics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG matL d1 dL pF)
open AutomorphicRepresentationsGL.Loc (ent)
open AutomorphicRepresentationsGL (matrixExpGL)
open BlockUnipotentRadical (eX eX_add eX_cont Dir IsArchimedeanCurve fG)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
def IsCurveWithTangent (γ : ℝ → GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  γ 0 = 1 ∧ HasDerivAt (fun t => ent (γ t)) (fun a b => M a b) 0
theorem IsCurveWithTangent.exp (X : Matrix (Fin n) (Fin n) ℂ) : IsCurveWithTangent (matrixExpGL X) X :=
  ⟨AutomorphicRepresentationsGL.Loc.expG_zero X, by simpa using AutomorphicRepresentationsGL.Loc.ent_deriv (1 : GL (Fin n) ℂ) X⟩
theorem IsCurveWithTangent.mul {γ γ' : ℝ → GL (Fin n) ℂ} {M M' : Matrix (Fin n) (Fin n) ℂ} (h : IsCurveWithTangent γ M) (h' : IsCurveWithTangent γ' M') :
    IsCurveWithTangent (fun t => γ t * γ' t) (M + M') := by
  refine ⟨by simp [h.1, h'.1], hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_⟩
  have ha : ∀ a c, HasDerivAt (fun t => (γ t).val a c) (M a c) 0 := fun a c => hasDerivAt_pi.1 (hasDerivAt_pi.1 h.2 a) c
  have hb : ∀ a c, HasDerivAt (fun t => (γ' t).val a c) (M' a c) 0 := fun a c => hasDerivAt_pi.1 (hasDerivAt_pi.1 h'.2 a) c
  simp only [ent, Units.val_mul, mul_apply]
  have := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (ha a c).mul (hb c b)
  convert this using 1
  all_goals simp [h.1, h'.1, Matrix.one_apply, Matrix.add_apply, Finset.sum_add_distrib]
theorem IsCurveWithTangent.small {γ : ℝ → GL (Fin n) ℂ} (h : IsCurveWithTangent γ 0) : (fun t => ent (γ t) - ent (1 : GL (Fin n) ℂ)) =o[𝓝 0] fun t : ℝ => t := by
  refine (hasDerivAt_iff_isLittleO_nhds_zero.1 h.2).congr_left fun t => ?_
  rw [zero_add, h.1, show (fun a b => (0 : Matrix (Fin n) (Fin n) ℂ) a b) = (0 : Fin n → Fin n → ℂ) from rfl, smul_zero, sub_zero]
theorem expG_neg_eq_inv (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : matrixExpGL (-X) t = (matrixExpGL X t)⁻¹ := by
  rw [← AutomorphicRepresentationsGL.Loc.expG_neg]
  exact Units.ext (by
    rw [AutomorphicRepresentationsGL.Loc.expG_val, AutomorphicRepresentationsGL.Loc.expG_val]
    congr 1
    simp)
variable {j : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n)}
theorem r1_small (D : Dir j) (hF : HUm F) (X Y : Matrix (Fin n) (Fin n) ℂ) (b : AutomorphicRepresentationsGL.GA K (Fin n)) :
    (fun t : ℝ => F (b * j (matrixExpGL X t) * j (matrixExpGL Y t)) - F (b * j (matrixExpGL X t)) - F (b * j (matrixExpGL Y t)) + F b) =o[𝓝 0]
      fun t => t := by
  obtain ⟨C, ε0, C0, e0, H⟩ := two_bd hF b
  obtain ⟨c1, r1, c10, r10, h1⟩ := (D.cur X).small
  obtain ⟨c2, r2, c20, r20, h2⟩ := (D.cur Y).small
  have c0 : 0 < max c1 c2 := lt_max_of_lt_left c10
  have o : (fun t : ℝ => t ^ 2) =o[𝓝 0] fun t => t := isLittleO_pow_id (by norm_num)
  refine (IsBigO.of_bound (C * (max c1 c2) ^ 2) ?_).trans_isLittleO o
  have ev : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ min (min r1 r2) (ε0 / max c1 c2) := by
    have hm : 0 < min (min r1 r2) (ε0 / max c1 c2) := lt_min (lt_min r10 r20) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hm] with t ht
    simpa [Real.dist_eq] using (Metric.mem_ball.1 ht).le
  filter_upwards [ev] with t ht
  by_cases t0 : t = 0
  · subst t0
    simp [AutomorphicRepresentationsGL.Loc.expG_zero]
  have p0 : 0 < |t| := abs_pos.2 t0
  have ta : |t| ≤ r1 := (ht.trans (min_le_left _ _)).trans (min_le_left _ _)
  have tb : |t| ≤ r2 := (ht.trans (min_le_left _ _)).trans (min_le_right _ _)
  have tc : max c1 c2 * |t| ≤ ε0 := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ c0] at this
    linarith
  have a := H (max c1 c2 * |t|) (max c1 c2 * |t|) (eX j X t) (eX j Y t) (by positivity) le_rfl tc ((D.cur X).fin t)
    ((D.cur Y).fin t) ((h1 t ta).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p0.le))
    ((h2 t tb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p0.le))
  have q1 : fG F (jG b * eX j X t * eX j Y t) = F (b * j (matrixExpGL X t) * j (matrixExpGL Y t)) := by
    rw [← map_mul, fG_mul]
  have q2 : fG F (jG b * eX j X t) = F (b * j (matrixExpGL X t)) := fG_mul _ _ _
  have q3 : fG F (jG b * eX j Y t) = F (b * j (matrixExpGL Y t)) := fG_mul _ _ _
  have q4 : fG F (jG b) = F b := by
    show F (tG (jG b)) = _
    rw [tG_jG_eq_self]
  rw [q1, q2, q3, q4] at a
  rw [show F (b * j (matrixExpGL X t) * j (matrixExpGL Y t)) - F (b * j (matrixExpGL X t)) - F (b * j (matrixExpGL Y t)) + F b =
    F (b * j (matrixExpGL X t) * j (matrixExpGL Y t)) - F (b * j (matrixExpGL X t)) - (F (b * j (matrixExpGL Y t)) - F b) by ring]
  refine a.trans (le_of_eq ?_)
  rw [norm_pow, Real.norm_eq_abs]
  ring
theorem r2_small (D : Dir j) (hp : ∀ g, pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) = 1)
    (hd : ∀ g, d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) ≤ ‖ent g - ent (1 : GL (Fin n) ℂ)‖)
    (hF : HUm F) (X Y : Matrix (Fin n) (Fin n) ℂ) (b : AutomorphicRepresentationsGL.GA K (Fin n)) :
    (fun t : ℝ => F (b * j (matrixExpGL (X + Y) t)) - F (b * j (matrixExpGL X t) * j (matrixExpGL Y t))) =o[𝓝 0] fun t => t := by
  have hxc : Continuous fun t : ℝ => jG b * eX j X t * eX j Y t :=
    (continuous_const.mul (eX_cont D X)).mul (eX_cont D Y)
  obtain ⟨C, ε0, C0, e0, H⟩ := one_bd hF ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hxc)
  have du : IsCurveWithTangent (fun t => matrixExpGL (-Y) t * matrixExpGL (-X) t * matrixExpGL (X + Y) t) 0 := by
    have := ((IsCurveWithTangent.exp (-Y)).mul (IsCurveWithTangent.exp (-X))).mul (IsCurveWithTangent.exp (X + Y))
    rwa [show -Y + -X + (X + Y) = 0 by abel] at this
  have dv : IsCurveWithTangent (fun t => matrixExpGL (-(X + Y)) t * matrixExpGL X t * matrixExpGL Y t) 0 := by
    have := ((IsCurveWithTangent.exp (-(X + Y))).mul (IsCurveWithTangent.exp X)).mul (IsCurveWithTangent.exp Y)
    rwa [show -(X + Y) + X + Y = 0 by abel] at this
  have uv : ∀ t, (matrixExpGL (-Y) t * matrixExpGL (-X) t * matrixExpGL (X + Y) t)⁻¹ = matrixExpGL (-(X + Y)) t * matrixExpGL X t * matrixExpGL Y t := fun t => by
    simp only [expG_neg_eq_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  have e1 : ∀ t, matrixExpGL X t * matrixExpGL Y t * (matrixExpGL (-Y) t * matrixExpGL (-X) t * matrixExpGL (X + Y) t) = matrixExpGL (X + Y) t := fun t => by
    simp only [expG_neg_eq_inv, mul_assoc, mul_inv_cancel_left]
  refine isLittleO_iff.2 fun δ δ0 => ?_
  have d0 : 0 < δ / (C + 1) := by positivity
  have evu := isLittleO_iff.1 du.small d0
  have evv := isLittleO_iff.1 dv.small d0
  have ev : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ min 1 (ε0 / (δ / (C + 1))) := by
    have hm : 0 < min 1 (ε0 / (δ / (C + 1))) := lt_min one_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hm] with t ht
    simpa [Real.dist_eq] using (Metric.mem_ball.1 ht).le
  filter_upwards [evu, evv, ev] with t a1 a2 a3
  by_cases t0 : t = 0
  · subst t0
    simp [AutomorphicRepresentationsGL.Loc.expG_zero]
  have p0 : 0 < |t| := abs_pos.2 t0
  rw [Real.norm_eq_abs] at a1 a2 ⊢
  set z := jG (j (matrixExpGL (-Y) t * matrixExpGL (-X) t * matrixExpGL (X + Y) t)) with hz
  have dl : dL z ≤ δ / (C + 1) * |t| := by
    refine max_le ((hd _).trans a1) ?_
    rw [hz, ← map_inv, ← map_inv, uv]
    exact (hd _).trans a2
  have t1 := (abs_le.1 (a3.trans (min_le_left _ _)))
  have t2 : δ / (C + 1) * |t| ≤ ε0 := by
    have := a3.trans (min_le_right _ _)
    rw [le_div_iff₀ d0] at this
    linarith
  have a := H _ ⟨t, ⟨t1.1, t1.2⟩, rfl⟩ (δ / (C + 1) * |t|) z (by positivity) t2 (hp _) dl
  have e2 : j (matrixExpGL X t) * j (matrixExpGL Y t) * j (matrixExpGL (-Y) t * matrixExpGL (-X) t * matrixExpGL (X + Y) t) = j (matrixExpGL (X + Y) t) := by
    rw [← map_mul, ← map_mul, e1]
  have e3 : eX j X t * eX j Y t * z = jG (j (matrixExpGL (X + Y) t)) := by
    show jG _ * jG _ * jG _ = _
    rw [← map_mul, ← map_mul, e2]
  have e4 : jG b * eX j X t * eX j Y t * z = jG b * jG (j (matrixExpGL (X + Y) t)) := by
    rw [← e3]
    simp only [mul_assoc]
  have q1 : fG F (jG b * eX j X t * eX j Y t * z) = F (b * j (matrixExpGL (X + Y) t)) := by
    rw [e4, fG_mul]
  have q2 : fG F (jG b * eX j X t * eX j Y t) = F (b * j (matrixExpGL X t) * j (matrixExpGL Y t)) := by
    rw [← map_mul, fG_mul]
  rw [q1, q2] at a
  refine a.trans ?_
  have : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  calc C * (δ / (C + 1) * |t|) = C / (C + 1) * (δ * |t|) := by ring
    _ ≤ 1 * (δ * |t|) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = δ * |t| := one_mul _
theorem lie_add (D : Dir j) (hp : ∀ g, pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) = 1)
    (hd : ∀ g, d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (j g)) ≤ ‖ent g - ent (1 : GL (Fin n) ℂ)‖)
    (hF : HUm F) (X Y : Matrix (Fin n) (Fin n) ℂ) (b : AutomorphicRepresentationsGL.GA K (Fin n)) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j (X + Y) F b = AutomorphicRepresentationsGL.lieDerivativeAlong j X F b + AutomorphicRepresentationsGL.lieDerivativeAlong j Y F b := by
  have hz : HasDerivAt (fun t => F (b * j (matrixExpGL (X + Y) t))) (AutomorphicRepresentationsGL.lieDerivativeAlong j X F b + AutomorphicRepresentationsGL.lieDerivativeAlong j Y F b) 0 := by
    refine hasDerivAt_iff_isLittleO_nhds_zero.2 ?_
    have l1 := hasDerivAt_iff_isLittleO_nhds_zero.1 (lie_has D hF X b)
    have l2 := hasDerivAt_iff_isLittleO_nhds_zero.1 (lie_has D hF Y b)
    refine (((r2_small D hp hd hF X Y b).add (r1_small D hF X Y b)).add (l1.add l2)).congr_left fun t => ?_
    simp only [zero_add, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one, smul_add]
    ring
  exact hz.deriv
theorem distToOne_complexPlaceEmbedding (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin n) ℂ) :
    d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (AutomorphicRepresentationsGL.jC w g)) ≤ ‖ent g - ent (1 : GL (Fin n) ℂ)‖ := by
  rw [d1, ← map_one jG]
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun a => pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun b => ?_
  have e1 := (norm_le_pi_norm ((ent g - ent (1 : GL (Fin n) ℂ)) a) b).trans (norm_le_pi_norm (ent g - ent (1 : GL (Fin n) ℂ)) a)
  refine max_le (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_) (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun v => ?_)
  · show ‖(1 : GL (Fin n) ℝ).val a b - (1 : GL (Fin n) ℝ).val a b‖ ≤ _
    simp
  · classical
    show ‖((Pi.mulSingle w g : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) v).val a b - (1 : GL (Fin n) ℂ).val a b‖ ≤ _
    by_cases h : v = w
    · subst h; rw [Pi.mulSingle_eq_same]; exact e1
    · rw [Pi.mulSingle_eq_of_ne h]; simp
theorem smoothG_complexPlace_of_uniform_moderate_growth (w : AutomorphicRepresentationsGL.CP K) (hF : HUm F) (a : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.SmoothG fun g => F (a * AutomorphicRepresentationsGL.jC w g) := by
  have D : Dir (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin n) w) := BlockUnipotentRadical.dir_C w
  have hp : ∀ g, pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jG (AutomorphicRepresentationsGL.jC w g)) = 1 := fun g => Units.ext (Matrix.ext fun a b => rfl)
  have L : BlockUnipotentRadical.LF (A := {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // HUm F}) (u := fun α g => α.1 (a * AutomorphicRepresentationsGL.jC w g))
      (d := fun α Y => ⟨AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) (Matrix.of Y) α.1, uniformModerate_lie D α.2 _⟩) :=
    { cont := fun α => by
        have e : (fun g => α.1 (a * AutomorphicRepresentationsGL.jC w g)) = fun g => fG α.1 (jG a * jG (AutomorphicRepresentationsGL.jC w g)) :=
          funext fun g => (fG_mul _ _ _).symm
        show Continuous fun g => α.1 (a * AutomorphicRepresentationsGL.jC w g)
        rw [e]
        exact α.2.cont.comp (continuous_const.mul (isClosedEmbedding_jG.continuous.comp D.cont))
      der := fun α Y g => by
        have e : (fun t => α.1 (a * AutomorphicRepresentationsGL.jC w (g * matrixExpGL (Matrix.of Y) t))) =
            fun t => α.1 (a * AutomorphicRepresentationsGL.jC w g * AutomorphicRepresentationsGL.jC w (matrixExpGL (Matrix.of Y) t)) := funext fun t => by
          rw [map_mul, mul_assoc]
        show HasDerivAt (fun t => α.1 (a * AutomorphicRepresentationsGL.jC w (g * matrixExpGL (Matrix.of Y) t))) _ 0
        rw [e]
        exact lie_has D α.2 _ _
      add := fun α Y Y' g => lie_add D hp (distToOne_complexPlaceEmbedding w) α.2 (Matrix.of Y) (Matrix.of Y') _
      smul := fun α c Y g => by
        have e : Matrix.of (c • Y) = (c : ℂ) • Matrix.of Y := by
          ext x y
          simp
        show AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) (Matrix.of (c • Y)) α.1 (a * AutomorphicRepresentationsGL.jC w g) = _
        rw [e]
        exact lie_smul D α.2 c _ _ }
  exact L.smooth ⟨F, hF⟩
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
