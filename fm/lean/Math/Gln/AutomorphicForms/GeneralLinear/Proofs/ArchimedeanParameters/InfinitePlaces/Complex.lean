import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem tr_pi (ι : Type) [Fintype ι] (x : ι → ℂ) : Algebra.trace ℂ (ι → ℂ) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun ℂ ι)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

theorem trace_real_pi_complex (ι : Type) [Fintype ι] (x : ι → ℂ) : Algebra.trace ℝ (ι → ℂ) x = ∑ i, 2 * (x i).re := by
  rw [← Algebra.trace_trace (S := ℂ), tr_pi, Algebra.trace_complex_apply, re_sum, Finset.mul_sum]

theorem ddC : dd ℂ = 2 := Complex.finrank_real_complex

variable {k : Type} [Field k] [NumberField k]

theorem e_eq (w : InfinitePlace k) (e : w.Completion ≃+* ℂ) (hc : Continuous e) (he : ∀ x : k, e (algebraMap k _ x) = w.embedding x) (y : w.Completion) :
    e y = InfinitePlace.Completion.extensionEmbedding w y := by
  induction y using InfinitePlace.Completion.induction_on with
  | hp => exact isClosed_eq hc (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
  | ih a =>
    rw [InfinitePlace.Completion.extensionEmbedding_coe]
    exact he (WithAbs.equiv w.1 a)

variable [IsTotallyComplex k]

theorem hC (w : InfinitePlace k) : w.IsComplex := IsTotallyComplex.isComplex w

instance instIsEmptySubtypeInfinitePlaceIsReal : IsEmpty {w : InfinitePlace k // w.IsReal} := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (hC w.1)) w.2⟩

variable (k) in
def ComplexPlacesRingEquiv : EE k ≃+* (InfinitePlace k → ℂ) where
  toFun x w := x.2 ⟨w, hC w⟩
  invFun y := (fun _ => 0, fun w => y w.1)
  left_inv x := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem sum_isComplex_eq_sum_infinitePlace {M : Type} [AddCommMonoid M] (f : {w : InfinitePlace k // w.IsComplex} → M) : ∑ w, f w = ∑ w : InfinitePlace k, f ⟨w, hC w⟩ :=
  (Equiv.sum_comp (Equiv.subtypeUnivEquiv hC).symm f).symm

theorem trace_eq_sum_two_mul_re (x : EE k) : Algebra.trace ℝ (EE k) x = ∑ w, 2 * (ComplexPlacesRingEquiv k x w).re := by
  rw [Algebra.trace_prod_apply, trace_real_pi_complex, Subsingleton.elim x.1 0, map_zero, zero_add, sum_isComplex_eq_sum_infinitePlace]
  rfl

theorem psi_infinite_eq_prod_complex_places (hp : AdelicAnalysis.St_psi) (x : EE k) : RankinSelbergDefinitions.psi (infiniteInclusion x) = ∏ w, ek (ComplexPlacesRingEquiv k x w) := by
  have h1 : IsIntegralAdele₂ (infiniteInclusion x) := fun v => by
    have : pv v (infiniteInclusion x) = 0 := rfl
    rw [this, norm_zero]; exact zero_le_one
  have h2 : pinf (infiniteInclusion x) = x := (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x
  simp only [ek]
  rw [(hp k).2.2.2.2 _ h1, h2, ee, trace_eq_sum_two_mul_re, ← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ddC]; push_cast; simp only [RCLike.re_eq_complex_re]; ring

theorem nrm_eq (x : EE k) : mixedEmbedding.norm x = ∏ w, md (ComplexPlacesRingEquiv k x w) := by
  rw [mixedEmbedding.norm_apply]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mixedEmbedding.normAtPlace_apply_of_isComplex (hC w), md, ddC, InfinitePlace.mult, if_neg (InfinitePlace.not_isReal_iff_isComplex.2 (hC w))]; rfl

variable (k) in
def ComplexPlacesData (hp : AdelicAnalysis.St_psi) : UniformInfinitePlaces k ℂ (InfinitePlace k) where
  E := ComplexPlacesRingEquiv k
  cont := continuous_pi fun w => show Continuous (fun x : EE k => x.2 ⟨w, hC w⟩) from (continuous_apply _).comp continuous_snd
  conti := show Continuous (fun y : InfinitePlace k → ℂ => ((fun _ => 0, fun w => y w.1) : EE k)) from Continuous.prodMk continuous_const (continuous_pi fun w => continuous_apply w.1)
  psi := psi_infinite_eq_prod_complex_places hp
  nrm := nrm_eq

theorem key (hp : AdelicAnalysis.St_psi) (w : InfinitePlace k) (e : w.Completion ≃+* ℂ) (hc : Continuous e) (he : ∀ x : k, e (algebraMap k _ x) = w.embedding x) (x : ℂ) :
    (infiniteInclusion ((ComplexPlacesData k hp).s w x) : Ad k) = (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm x), 0) := by
  refine Prod.ext ?_ rfl
  have h1 : (infiniteInclusion ((ComplexPlacesData k hp).s w x) : Ad k).1 = (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm ((ComplexPlacesRingEquiv k).symm (Pi.single w x)) := rfl
  rw [h1]
  rw [RingEquiv.symm_apply_eq, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  refine Prod.ext (Subsingleton.elim _ _) (funext fun w' => ?_)
  show (Pi.single w x : InfinitePlace k → ℂ) w'.1 = _
  by_cases h : w'.1 = w
  · obtain ⟨w'', hw''⟩ := w'
    subst h
    simp only [Pi.single_eq_same]
    rw [← e_eq _ e hc he, e.apply_symm_apply]
  · simp only [Pi.single_eq_of_ne h, map_zero]

theorem main : AdelicAnalysis.St_psi → TotallyComplexArchimedeanIdentification := by
  intro hp k _ _ _
  refine ⟨ComplexPlacesData k hp, fun n w e hc he => ?_⟩
  refine MonoidHom.ext fun g => Units.ext (Matrix.ext fun a b => ?_)
  have h1 : (jA (ComplexPlacesData k hp) w g).val = 1 + (((1 : Matrix (Fin n) (Fin n) (EE k)) + (g.val - 1).map ((ComplexPlacesData k hp).s w)) - 1).map infiniteInclusion := rfl
  rw [h1, add_sub_cancel_left]
  simp only [Matrix.add_apply, Matrix.map_apply, key hp w e hc he]
  rfl

end GeneralLinearForms.Proofs₂.ComplexInfinitePlaces
