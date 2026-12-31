import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Counting.DeterminantBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.Index
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem exists_eq_infinite_part_mul_level (hc : AdelicAnalysis.St_cmp) (M : (Ad k)ˣ) (y : G k n) (hy : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M) :
    ∃ κ : G k n, y = jE (glInfiniteComponent y) * κ ∧ Near Set.univ 0 M κ ∧ glInfiniteComponent κ = 1 ∧ ∀ v, gv v κ ∈ KO v n := by
  have h1 : glInfiniteComponent ((jE (glInfiniteComponent y))⁻¹ * y : G k n) = 1 := by
    rw [map_mul, map_inv, ((hc k n).jE _).1]; simp
  have h2 : ∀ v, gv v ((jE (glInfiniteComponent y))⁻¹ * y : G k n) = gv v y := fun v => by
    rw [map_mul, map_inv, ((hc k n).jE _).2 v]; simp
  refine ⟨(jE (glInfiniteComponent y))⁻¹ * y, by simp, ⟨by rw [h1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩, h1, fun v => ?_⟩
  · rw [h2 v]; exact hy v
  · rw [h2 v]; exact (hy v).1

theorem md_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

theorem det_place_component (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : GL (Fin n) (EE k)) : (A.gI i x).val.det = A.E x.val.det i := by
  have : (A.gI i x).val = x.val.map ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom) := rfl
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

theorem det_ne (x : GL (Fin n) 𝕜) : x.val.det ≠ 0 := by
  have hu : IsUnit x.val.det := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  exact hu.ne_zero

theorem lnd_eq_sum_log_md_det (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (A : UniformInfinitePlaces k 𝕜 ι) (M : (Ad k)ˣ) (y : G k n) (hy : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M) :
    lnd y = ∑ i, Real.log (md (gA A i y).val.det) := by
  obtain ⟨κ, h1, -, h3, h4⟩ := exists_eq_infinite_part_mul_level hc M y hy
  have h5 : lnd y = lnd (jE (glInfiniteComponent y) : G k n) := by
    conv_lhs => rw [h1]
    rw [GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.logDet_eq_zero_of_integral_everywhere hb hl κ h3 h4, add_zero]
  rw [h5, GeneralLinearForms.Proofs₂.ConjugateLatticePointBound.logNormDet_archEmbed (hc k n), A.nrm, Real.log_prod (fun i _ => ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← det_place_component]; rfl
  · rw [← det_place_component]; exact (md_pos (det_ne _)).ne'

theorem exp_mul_log_norm_det_eq_prod_of_mem (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (A : UniformInfinitePlaces k 𝕜 ι) (M : (Ad k)ˣ) (y : G k n) (hy : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M) (w : ℂ) :
    exp (w * lnd y) = ∏ i, mp (gA A i y).val.det w := by
  rw [lnd_eq_sum_log_md_det hb hc hl A M y hy]; unfold mp
  rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]

theorem cont_mp (w : ℂ) : Continuous fun x : GL (Fin n) 𝕜 => mp x.val.det w := by
  unfold mp
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  have h1 : Continuous fun x : GL (Fin n) 𝕜 => md x.val.det :=
    GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_modulus₄.comp (Continuous.matrix_det Units.continuous_val)
  exact h1.log fun x => (md_pos (det_ne x)).ne'

theorem mp_div {t : 𝕜} (h : t ≠ 0) (w : ℂ) (m : ℕ) : mp t w / (md t : ℂ) ^ m = mp t (w - m) := by
  unfold mp
  have h1 : (md t : ℂ) = exp (Real.log (md t)) := by rw [← Complex.ofReal_exp, Real.exp_log (md_pos h)]
  rw [h1, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1; ring

theorem bT_vec_ginf_eq_prod (A : UniformInfinitePlaces k 𝕜 ι) (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (y : G k n) :
    bT A Ψ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) = ∏ i, Ψ i (gA A i y).val := by
  unfold bT
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1; funext a c
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  rw [finProdFinEquiv_symm_apply] at h
  have ha : (finProdFinEquiv (a, c)).divNat = a := (Prod.ext_iff.1 h).1
  have hc' : (finProdFinEquiv (a, c)).modNat = c := (Prod.ext_iff.1 h).2
  simp only [MatrixZetaIntegrals.vec]; rw [ha, hc']; rfl

theorem core [AdeleTopologyProperties k] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (M : (Ad k)ˣ) (c₀ : ℝ)
    (hz : ∀ F : (ι → GL (Fin n) 𝕜) → ℂ, Continuous F → ∫ y in LocalZetaFunction.AdelicPrincipalCongruenceSet n M, F (fun i => gA A i y) ∂Measure.haar = c₀ * ∫ X : ι → GodementJacquet.Mx n 𝕜, (if h : ∀ i, IsUnit (of (X i)) then F fun i => (h i).unit else 0) / ∏ i, (md (of (X i)).det : ℂ) ^ n ∂Measure.pi fun _ : ι => GodementJacquet.muM μ n n)
    (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (hΨ : ∀ i, Continuous (Ψ i)) (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (s w : ℂ) (hw : w = s + (n - 1) / 2)
    (P : G k n → ℂ) (hP : ∀ y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M, P y = (∏ i, Ψ i (gA A i y).val) * m (fun i => gA A i y) * exp (w * lnd y)) :
    ∫ y in LocalZetaFunction.AdelicPrincipalCongruenceSet n M, P y ∂Measure.haar = c₀ * ArchimedeanZetaIntegral₃ μ Ψ m s := by
  have hF : Continuous fun x : ι → GL (Fin n) 𝕜 => (∏ i, Ψ i (x i).val) * m x * ∏ i, mp (x i).val.det w :=
    by
    have h1 : ∀ i, Continuous fun x : ι → GL (Fin n) 𝕜 => Ψ i (x i).val := fun i => (hΨ i).comp ((Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜)).comp (continuous_apply i))
    have h2 : ∀ i, Continuous fun x : ι → GL (Fin n) 𝕜 => mp (x i).val.det w := fun i => (cont_mp w).comp (continuous_apply i)
    exact ((continuous_finsetProd _ fun i _ => h1 i).mul hm).mul (continuous_finsetProd _ fun i _ => h2 i)
  have hms : MeasurableSet (LocalZetaFunction.AdelicPrincipalCongruenceSet n M) := by
    have := GeneralLinearForms.Proofs₂.LevelIndex₂.measurableSet_congruence_domain (hb k) (hc k n) M M ∅
    simpa using this
  rw [setIntegral_congr_fun hms (g := fun y => (fun x : ι → GL (Fin n) 𝕜 => (∏ i, Ψ i (x i).val) * m x * ∏ i, mp (x i).val.det w) fun i => gA A i y)
    (fun y hy => by rw [hP y hy, exp_mul_log_norm_det_eq_prod_of_mem hb hc hl A M y hy]), hz _ hF]
  unfold ArchimedeanZetaIntegral₃
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ZIi]
  by_cases h : ∀ i, IsUnit (of (X i))
  · rw [dif_pos h, dif_pos h, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 : (of (X i)).det ≠ 0 := det_ne (h i).unit
    have : ((h i).unit : GL (Fin n) 𝕜).val = of (X i) := rfl
    rw [this, mp_div h0, hw]; congr 1; ring
  · rw [dif_neg h, dif_neg h]; simp

end GeneralLinearForms.Proofs₂.ProductIntegral
