import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHaarModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

section vol
variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.mixedEmbedding

theorem norm_split (x : mixedSpace K) : mixedEmbedding.norm x =
    (∏ w : {w : InfinitePlace K // IsReal w}, |x.1 w|) * ∏ w : {w : InfinitePlace K // IsComplex w}, Complex.normSq (x.2 w) := by
  rw [mixedEmbedding.norm_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => IsReal w)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isReal w.2, mult, if_pos w.2, pow_one, Real.norm_eq_abs]
  · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex) _ _ fun w => ?_
    have hw : IsComplex w.1 := not_isReal_iff_isComplex.1 w.2
    rw [normAtPlace_apply_of_isComplex hw, mult, if_neg w.2, Complex.normSq_eq_norm_sq]
    rfl

theorem det_mul (x : mixedSpace K) : |LinearMap.det (LinearMap.mulLeft ℝ x)| = mixedEmbedding.norm x := by
  have e : LinearMap.mulLeft ℝ x = LinearMap.prodMap
      (LinearMap.pi fun w => (LinearMap.mulLeft ℝ (x.1 w)).comp (LinearMap.proj w))
      (LinearMap.pi fun w => (LinearMap.mulLeft ℝ (x.2 w)).comp (LinearMap.proj w)) := by
    ext y <;> simp
  rw [e, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, norm_split, abs_mul, Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp
  · refine Finset.prod_congr rfl fun w _ => ?_
    have : LinearMap.det (LinearMap.mulLeft ℝ (x.2 w)) = Algebra.norm ℝ (x.2 w) := rfl
    rw [this, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

theorem vol_mul (x : mixedSpace K) (s : Set (mixedSpace K)) :
    volume ((x * ·) '' s) = ENNReal.ofReal (mixedEmbedding.norm x) * volume s := by
  have := Measure.addHaar_image_linearMap (volume : Measure (mixedSpace K)) (LinearMap.mulLeft ℝ x) s
  rw [det_mul] at this
  exact this
end vol

end GeneralLinearForms.Proofs₂.AdelicHaarModulus
