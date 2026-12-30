import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.VectorNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.MaximalIdealPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

def binomialSubstCp (a : ℤ_[p]) (f : MvPowerSeries (Fin 1) ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  subst (fun _ : Fin 1 => (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 : MvPowerSeries (Fin 1) ℂ_[p])) f

def cocycleMatrixCp (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p]) :=
  (U a).map (MvPowerSeries.map (rankOneBaseCp p).ι)

theorem cocycleOperator_apply (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p])
    (v : cpSeriesVector p R) :
    cocycleOperator p U a v = (cocycleMatrixCp U a).mulVec (fun i => binomialSubstCp a (v i)) := rfl

theorem cpSeriesVector_mulVec_apply (Q : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p]))
    (w : cpSeriesVector p R) (i : Fin R) : Q.mulVec w i = ∑ j, Q i j * w j := rfl

theorem iota_norm (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ = ‖x‖ := by
  show ‖(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq ((x : ℤ_[p]) : ℚ_[p])‖ = _
  rw [(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq_norm, PadicInt.norm_def]

theorem norm_rankOneBaseCp_coe_le_one (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ ≤ 1 := by
  rw [iota_norm]; exact PadicInt.norm_le_one x

theorem map_subst_eq_binomialSubstCp_map (a : ℤ_[p]) (f : padicIntSeries p) :
    (MvPowerSeries.map (rankOneBaseCp p).ι (binomialSubstPadicInt p a f) : MvPowerSeries (Fin 1) ℂ_[p]) =
      binomialSubstCp a (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  show (MvPowerSeries.map (rankOneBaseCp p).ι
      (MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1) f) :
        MvPowerSeries (Fin 1) ℂ_[p]) =
    MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1)
      (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p])
  refine (map_subst (AbsoluteGrothendieck.SenOperatorRankOne.A.hasSubst_padicInt_binomial_sub_one p a) (h := (rankOneBaseCp p).ι) f).trans ?_
  congr 1
  funext i
  rw [map_sub, map_one]
  congr 1

theorem binomialSubstCp_hom (a : ℤ_[p]) (x : MvPowerSeries (Fin 1) ℂ_[p]) :
    binomialSubstCp a x = (substAlgHom (R := ℂ_[p]) (hasSubst_complexPadic_binomial_sub_one p a)).toRingHom x := by
  show subst _ x = _
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

theorem binomialSubstCp_comp (a b : ℤ_[p]) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    binomialSubstCp a (binomialSubstCp b f) = binomialSubstCp (a * b) f := by
  unfold binomialSubstCp
  rw [subst_comp_subst_apply (hasSubst_complexPadic_binomial_sub_one p b) (hasSubst_complexPadic_binomial_sub_one p a)]
  congr 1
  funext i
  rw [subst_sub (hasSubst_complexPadic_binomial_sub_one p a), subst_padicBinomialSeries, mul_comm b a]
  congr 1
  have h1 := map_one (substAlgHom (R := ℂ_[p]) (hasSubst_complexPadic_binomial_sub_one p a))
  rwa [coe_substAlgHom] at h1

theorem map_padicIntSeries_mem_and_gaussNorm_le_one (f : padicIntSeries p) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r)
        (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p]) ≤ 1 := by
  have hc : ∀ n, ‖oneVarMvSeriesCoeff (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p]) n‖ ≤ 1 :=
    fun n => by rw [oneVarMvSeriesCoeff, coeff_map]; exact norm_rankOneBaseCp_coe_le_one _
  refine ⟨?_, discGaussNorm_le_of_forall_coeff r 1 zero_le_one _ fun n => ?_⟩
  · rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    calc _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = r ^ n := one_mul _
  · calc _ ≤ 1 * 1 := mul_le_mul (hc n) (pow_le_one₀ hr0 hr1.le) (by positivity) zero_le_one
      _ = 1 := one_mul _

theorem vectorGaussNorm_mulVec_le₂ (r : ℝ) (hr : 0 ≤ r)
    (Q : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p])) (B : ℝ) (hB : 0 ≤ B)
    (hQ : ∀ i j, Q i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hQB : ∀ i j, polyradiusGaussNorm (fun _ : Fin 1 => r) (Q i j) ≤ B)
    (w : cpSeriesVector p R) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    (∀ i, Q.mulVec w i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) ∧
      vectorGaussNorm r (Q.mulVec w) ≤ B * vectorGaussNorm r w := by
  have hm : ∀ i, Q.mulVec w i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := fun i => by
    rw [cpSeriesVector_mulVec_apply]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hQ i j) (hw j)
  refine ⟨hm, vectorGaussNorm_le_of_forall_le r _ (mul_nonneg hB (vectorGaussNorm_nonneg r w)) _ fun i => ?_⟩
  rw [cpSeriesVector_mulVec_apply]
  refine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.oneVarGaussNorm_sum_le hr _ _ (fun j _ => Subring.mul_mem _ (hQ i j) (hw j))
    (mul_nonneg hB (vectorGaussNorm_nonneg r w)) fun j _ => ?_
  refine (discGaussNorm_mul_le r hr _ _ (hQ i j) (hw j)).trans ?_
  exact mul_le_mul (hQB i j) (polyradiusGaussNorm_le_vectorGaussNorm r w j) (discGaussNorm_nonneg r _) hB

theorem constantCoeff_binomial_sub_one (a : ℤ_[p]) :
    constantCoeff (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 : MvPowerSeries (Fin 1) ℂ_[p]) = 0 := by
  rw [map_sub, map_one, constantCoeff_padicBinomialSeries, sub_self]

theorem norm_coeff_binomial_sub_one_le (a : ℤ_[p]) (n : ℕ) :
    ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 : MvPowerSeries (Fin 1) ℂ_[p]) n‖ ≤ 1 := by
  rw [bin_sub_c]
  split_ifs
  · simp
  · exact bin_c_le _ norm_rankOneBaseCp_coe_le_one a n

theorem binomialSubstCp_mem (a : ℤ_[p]) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) ℂ_[p]) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    binomialSubstCp a f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (binomialSubstCp a f) ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  subst_integral_mem_tateAlgebra_and_gaussNorm_le r hr0 hr1 _ (constantCoeff_binomial_sub_one a) (norm_coeff_binomial_sub_one_le a) f hf

theorem cocycleMatrixCp_mem (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (i j : Fin R) :
    cocycleMatrixCp U a i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧ polyradiusGaussNorm (fun _ : Fin 1 => r) (cocycleMatrixCp U a i j) ≤ 1 :=
  map_padicIntSeries_mem_and_gaussNorm_le_one (U a i j) r hr0 hr1

theorem hasOperatorNormLe_op (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : hasOperatorNormLe p r 1 (cocycleOperator p U a) := fun v hv => by
  rw [cocycleOperator_apply]
  have hs : ∀ i, binomialSubstCp a (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    fun i => (binomialSubstCp_mem a r hr0 hr1 (v i) (hv i)).1
  obtain ⟨h1, h2⟩ := vectorGaussNorm_mulVec_le₂ r hr0 (cocycleMatrixCp U a) 1 zero_le_one
    (fun i j => (cocycleMatrixCp_mem U a r hr0 hr1 i j).1)
    (fun i j => (cocycleMatrixCp_mem U a r hr0 hr1 i j).2) (fun i => binomialSubstCp a (v i)) hs
  refine ⟨h1, h2.trans ?_⟩
  rw [one_mul, one_mul]
  exact vectorGaussNorm_le_of_forall_le r _ (vectorGaussNorm_nonneg r v) _ fun i =>
    (binomialSubstCp_mem a r hr0 hr1 (v i) (hv i)).2.trans (polyradiusGaussNorm_le_vectorGaussNorm r v i)

theorem cocycleMatrixCp_mul {m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) (a b : ℤ_[p]) (ha : isOneModPow p m0 a) (hb : isOneModPow p m0 b) :
    cocycleMatrixCp U (a * b) = cocycleMatrixCp U a * (cocycleMatrixCp U b).map (binomialSubstCp a) := by
  rw [cocycleMatrixCp, hG.2.2.1 a b ha hb]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, cocycleMatrixCp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_subst_eq_binomialSubstCp_map]

theorem cocycleOperator_mul {m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) (a b : ℤ_[p]) (ha : isOneModPow p m0 a) (hb : isOneModPow p m0 b) :
    cocycleOperator p U (a * b) = cocycleOperator p U a * cocycleOperator p U b := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, cocycleOperator_apply, cocycleOperator_apply, cocycleOperator_apply]
  set F := (substAlgHom (R := ℂ_[p]) (hasSubst_complexPadic_binomial_sub_one p a)).toRingHom with hFdef
  have e : (fun i => binomialSubstCp a ((cocycleMatrixCp U b).mulVec (fun i => binomialSubstCp b (v i)) i)) =
      ((cocycleMatrixCp U b).map (binomialSubstCp a)).mulVec (fun i => binomialSubstCp (a * b) (v i)) := by
    funext i
    rw [binomialSubstCp_hom, RingHom.map_mulVec]
    have hmap : (cocycleMatrixCp U b).map F = (cocycleMatrixCp U b).map (binomialSubstCp a) := by
      refine Matrix.ext fun k l => ?_
      simp only [Matrix.map_apply]
      exact (binomialSubstCp_hom a _).symm
    have hvec : (F ∘ fun i => binomialSubstCp b (v i)) = fun i => binomialSubstCp (a * b) (v i) := by
      funext k
      simp only [Function.comp]
      rw [← binomialSubstCp_hom, binomialSubstCp_comp]
    rw [hmap, hvec]
  rw [e, Matrix.mulVec_mulVec, cocycleMatrixCp_mul hG a b ha hb]

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
