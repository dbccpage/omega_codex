import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualCharacters
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LabelledPrincipalSeries

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem ent {R : Type} [CommRing R] {n : ℕ} (y : GL (Fin n) R) (a b : Fin n) : (wl n * transposeInverse₃ y * wl n).val a b = y⁻¹.val (Fin.rev b) (Fin.rev a) := by
  have h1 : ∀ c d : Fin n, (wl n : GL (Fin n) R).val c d = if Fin.rev c = d then 1 else 0 := fun c d => by
    simp [wl, Matrix.one_apply]
  have h2 : ∀ c d : Fin n, (transposeInverse₃ y).val c d = y⁻¹.val d c := fun c d => rfl
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply, h1, h2]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · rw [Finset.sum_eq_single (Fin.rev a)]
    · simp
    · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [if_neg (fun h => hc (by rw [← h, Fin.rev_rev])), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SymmetricFunctions Matrix in
theorem longWeyl_mul_transposeInv_diagonal_mul_longWeyl {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) : wl n * transposeInverse₃ (dg t) * wl n = dg fun a => (t (Fin.rev a))⁻¹ := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ent]
  show (diagonal fun i => (((t i)⁻¹ : Rˣ) : R)) (Fin.rev b) (Fin.rev a) = (diagonal fun i => (((t (Fin.rev i))⁻¹ : Rˣ) : R)) a b
  simp only [diagonal_apply, Fin.rev_inj]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg fun h => hab h.symm]

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SymmetricFunctions GeneralLinearForms.LocalZetaFunction Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → DualInvolutionLocalProperties → DualOfInducedFunction := by
  intro hq _ _ hbas _ _ _ _ _ _ _ _ hwl _ _ _ _ _ _ _ _ _ _ k _ _ v ϖ t n L F _ hlen hInd y τ g hy
  have B := hbas k
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq1).ne'
  obtain ⟨k1, kw1, kw2, kuni, -, -⟩ := hwl (v.adicCompletion k) n
  have thK_mul : ∀ g g' : GL (Fin n) (v.adicCompletion k), wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(k1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← kw2]; group
  show F (wl n * transposeInverse₃ (y * dg τ * g) * wl n) = _ * F (wl n * transposeInverse₃ g * wl n)
  rw [thK_mul, thK_mul, longWeyl_mul_transposeInv_diagonal_mul_longWeyl, hInd _ _ _ (kuni y hy).1, ← Equiv.prod_comp Fin.revPerm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hi : i.val < L.length := by rw [hlen]; exact i.isLt
  have hr : (Fin.rev i).val < L.length := by rw [hlen]; exact (Fin.rev i).isLt
  have hrv : (Fin.rev i).val = L.length - 1 - i.val := by rw [Fin.val_rev, hlen]; omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ‖(τ i).val‖ = q v ^ (-j) := ⟨-WithZero.log (Valued.v (τ i).val), ((B.nrm v _).2.1 _).1 (by
    rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 (τ i).ne_zero)])⟩
  have e1 : (-Real.log ‖(τ i).val‖ / Real.log (q v) : ℝ) = (j : ℝ) := by
    rw [hj, Real.log_zpow]; push_cast; field_simp
  have hji : ‖((τ i)⁻¹ : (v.adicCompletion k)ˣ).val‖ = q v ^ j := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hj, _root_.zpow_neg, inv_inv]
  have e2 : (-Real.log ‖((τ i)⁻¹ : (v.adicCompletion k)ˣ).val‖ / Real.log (q v) : ℝ) = ((-j : ℤ) : ℝ) := by
    rw [hji, Real.log_zpow]; push_cast; field_simp
  have g1 : (L.reverse.map fun x => x⁻¹).getD i.val (1, 1) = (L.getD (Fin.rev i).val (1, 1))⁻¹ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hr, List.getElem_map, List.getElem_reverse]
    simp only [hrv]
  have g2 : ((L.reverse.map fun x => x⁻¹).map Prod.snd).getD i.val 1 = ((L.map Prod.snd).getD (Fin.rev i).val 1)⁻¹ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_reverse]
    simp only [hrv]; rfl
  show chX v _ _ _ _ * _ = chX v _ _ _ _ * _
  unfold chX chU
  beta_reduce
  rw [g1, g2, e1, e2, Complex.ofReal_intCast, Complex.ofReal_intCast, Complex.cpow_intCast, Complex.cpow_intCast, hj, hji]
  have c1 : cx v (L.getD (Fin.rev i).val (1, 1)).1.1 (τ i)⁻¹ = cx v ((L.getD (Fin.rev i).val (1, 1))⁻¹).1.1 (τ i) := by
    show (((L.getD (Fin.rev i).val (1, 1)).1.1 (τ i)⁻¹ : ℂˣ) : ℂ) = ((((L.getD (Fin.rev i).val (1, 1)).1.1)⁻¹ (τ i) : ℂˣ) : ℂ)
    rw [map_inv]; rfl
  have c2 : (q v ^ j) ^ (((n : ℝ) - 1) / 2 - ((Fin.rev i).val : ℝ)) = (q v ^ (-j)) ^ (((n : ℝ) - 1) / 2 - (i.val : ℝ)) := by
    have hc : ((Fin.rev i).val : ℝ) = (n : ℝ) - 1 - i.val := by
      rw [Fin.val_rev]; have := i.isLt; push_cast [Nat.cast_sub (show i.val + 1 ≤ n by omega)]; ring
    rw [hc, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
    congr 1; push_cast; ring
  rw [c1, c2, _root_.zpow_neg, _root_.inv_zpow]

end GeneralLinearForms.Proofs₂.IwahoriDualCharacters
