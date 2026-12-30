import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.InterpolatingFunctions
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.RatioReduction
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.DivisionByDifference
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.GenericPointField
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.DimensionSemicontinuity
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.SimplePoleConstant
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports

noncomputable section

open Classical

namespace PadicSections.G.Mv.ValueDivisorTransport

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem value_algebraMap_mul (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) (c : Ω) {f : C.F}
    (hf : f ∈ V.1) : algebraMap Ω C.F c * f ∈ V.1 ∧ C.vl V (algebraMap Ω C.F c * f) = c * C.vl V f := by
  have h := C.placeValue_sum_algebraMap_mul hF hΩ V ![c] ![f] (fun i => by fin_cases i; simpa)
  simpa using h

theorem value_sub_of_mem (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f f' : C.F}
    (hf : f ∈ V.1) (hf' : f' ∈ V.1) : C.vl V (f - f') = C.vl V f - C.vl V f' := by
  have h := (C.placeValue_sum_algebraMap_mul hF hΩ V ![1, -1] ![f, f'] (fun i => by fin_cases i <;> simpa)).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul,
    map_neg, neg_mul] at h
  rw [sub_eq_add_neg, h]; ring

theorem value_eq_zero_of_divisor_eq_neg_one {D : C.Dv} {V : C.CurvePlace₂} (hD : D V = -1) {f : C.F} (hf : f ∈ LSp D) (t : C.F)
    (ht : IsUnif V t) : f ∈ V.1 ∧ C.vl V f = 0 := by
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [hD, neg_neg, zpow_one] at h
  have h1 : V.1.valuation f < 1 := lt_of_le_of_lt h ht.1
  exact ⟨(ValuationSubring.valuation_le_one_iff _ _).1 h1.le, ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one V h1⟩

theorem exists_eq_algebraMap_of_mem_lSp {D : C.Dv} (hD : 0 ≤ D) (hℓ : C.ℓ D = 1) (hFD : FiniteDimensional Ω (LSp D))
    {f : C.F} (hf : f ∈ LSp D) : ∃ c : Ω, f = algebraMap Ω C.F c := by
  have h1 := PadicSections.G.Mv.one_mem_riemannRochSpace_of_nonneg D hD
  have hle : Submodule.span Ω {(1 : C.F)} ≤ LSp D := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
  have heq : Submodule.span Ω {(1 : C.F)} = LSp D := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_singleton one_ne_zero]; exact hℓ.symm
  rw [← heq, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩

theorem mapDomain_sum_pnt_of_fixed (rp : C.CurvePlace₂ → C.CurvePlace₂) {n : ℕ} (E : Fin n → C.CurvePlace₂) (hE : ∀ i, rp (E i) = E i) :
    Finsupp.mapDomain rp (∑ i, C.pnt (E i)) = ∑ i, C.pnt (E i) := by
  rw [Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold Cv.pnt; rw [Finsupp.mapDomain_single, hE i]

theorem map_nInf (rp : C.CurvePlace₂ → C.CurvePlace₂) (hI : rp C.inf = C.inf) (N : ℤ) :
    Finsupp.mapDomain rp (C.nInf N) = C.nInf N := by
  unfold Cv.nInf
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hI]

end

end PadicSections.G.Mv.ValueDivisorTransport
