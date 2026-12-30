import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.TeichmullerInjective
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.FiltrationMap

noncomputable section

namespace PadicSections
namespace G
namespace ReductionFiltrationProof

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem red_mk (om : TeichmullerMapData k p) (q κ : ℕ) (w : ConstructionWittRing om q) :
    red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ w := by
  unfold red
  rw [Ideal.Quotient.factor_mk]

theorem red_surj (om : TeichmullerMapData k p) (q κ : ℕ) :
    Function.Surjective (red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) := by
  unfold red
  exact Ideal.Quotient.factor_surjective _

theorem red_pi (om : TeichmullerMapData k p) (q κ : ℕ) :
    red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ
      (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}) ((p : ConstructionWittRing om q) ^ κ)) = 0 := by
  rw [red_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem red_ker (om : TeichmullerMapData k p) (q κ : ℕ) (x : WittLevelRing om q (κ + 1))
    (hx : red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ x = 0) :
    ∃ y, x = Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}) ((p : ConstructionWittRing om q) ^ κ) * y := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [red_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨Ideal.Quotient.mk _ c, by rw [← map_mul, mul_comm]⟩

theorem teichmullerLift_zero₃ (om : TeichmullerMapData k p) (q : ℕ) : tk om q (0 : k) = 0 := by
  have h1 : om.om (algebraMap k (AlgebraicClosure k) 0) = 0 := by rw [map_zero]; exact om.zero
  have h : om.om (algebraMap k (AlgebraicClosure k) 0) ∈ TeichmullerWittSubring k om q := by
    rw [h1]; exact Subring.zero_mem _
  unfold tk
  rw [dif_pos h]
  exact Subtype.ext h1

theorem teichmullerPolyLift_zero (om : TeichmullerMapData k p) (q κ : ℕ) : coefficientwiseWittLift om q κ 0 = 0 := by
  unfold coefficientwiseWittLift
  exact sum_zero_index _

theorem teichmullerPolyLift_one (om : TeichmullerMapData k p) (q κ : ℕ) : coefficientwiseWittLift om q κ 1 = 1 := by
  unfold coefficientwiseWittLift
  rw [← C_1, sum_C_index (by rw [teichmullerLift_zero₃, map_zero, monomial_zero_right]), RedFiltA.teichmullerLift_one₃, map_one, monomial_zero_left, C_1]

theorem teichmullerPolyLift_map_reduction (om : TeichmullerMapData k p) (q κ : ℕ) (c : k[X]) :
    (coefficientwiseWittLift om q (κ + 1) c).map (red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) = coefficientwiseWittLift om q κ c := by
  unfold coefficientwiseWittLift
  rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_monomial, red_mk]

theorem coeff_liftedBivariatePoly (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k))
    (n : ℕ) : (LevelPolynomialLift om q κ Fs Fb).coeff n =
      algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ (Fb.coeff n)) := by
  unfold LevelPolynomialLift
  rw [coeff_sum, Polynomial.sum_def]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, notMem_support_iff.mp hn, teichmullerPolyLift_zero, map_zero]), if_pos rfl]

open Classical in
theorem image_red_Yk_succ (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k) :
    (TeichmullerLiftedPoints om q (κ + 1) Fs).image (red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) = TeichmullerLiftedPoints om q κ Fs := by
  unfold TeichmullerLiftedPoints
  rw [Finset.image_image]
  congr 1

open Classical in
theorem injOn_red_Yk_succ [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k) (κ : ℕ) (hκ : 1 ≤ κ)
    (Fs : Finset k) :
    Set.InjOn (red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set (WittLevelRing om q (κ + 1))) := by
  intro x hx y hy hxy
  unfold TeichmullerLiftedPoints at hx hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rw [red_mk, red_mk] at hxy
  rw [RedFiltA.eq_of_mk_teichmullerLift_eq om q hq κ hκ a b hxy]

theorem reductionFiltration_holds : PadicSections.G.GeoOfAxPl.RedFilt := by
  intro p _ k _ _ _ om q hq Fs Fb hFb κ r hr
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have hsub : Subsingleton (LevelAdjoinRootRing om q 0 Fs Fb) := by
      have h0 : ∀ x : WittLevelRing om q 0, x = 0 := by
        intro x
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.span_singleton_one]
        exact Submodule.mem_top
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_zero (algebraMap (WittLevelRing om q 0) (LevelAdjoinRootRing om q 0 Fs Fb)),
        ← map_one (algebraMap (WittLevelRing om q 0) (LevelAdjoinRootRing om q 0 Fs Fb)), h0 1]
    have hπ : algebraMap (WittLevelRing om q (0 + 1)) (LevelAdjoinRootRing om q (0 + 1) Fs Fb)
        (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (0 + 1)}) ((p : ConstructionWittRing om q) ^ 0)) = 1 := by
      rw [pow_zero, map_one, map_one]
    refine ⟨fun a => ⟨fun _ => ⟨a, by rw [hπ, one_mul]⟩, fun _ => Subsingleton.elim _ _⟩,
      fun m => ?_, fun m a ha _ => ⟨a, ha, by rw [hπ, one_mul]⟩⟩
    apply le_antisymm
    · rintro _ ⟨a, _, rfl⟩
      rw [Subsingleton.elim (r.toAddMonoidHom a) 0]
      exact AddSubgroup.zero_mem _
    · intro x _
      rw [Subsingleton.elim x 0]
      exact AddSubgroup.zero_mem _
  · classical
    have hy := hr.2.1
    have ht := hr.2.2
    unfold yk at hy
    unfold levelAdjoinedRoot at ht
    exact RedFiltD.main (red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (red_surj om q κ) _ (red_pi om q κ)
      (red_ker om q κ) (TeichmullerLiftedPoints om q (κ + 1) Fs) (TeichmullerLiftedPoints om q κ Fs) (image_red_Yk_succ om q κ Fs)
      (injOn_red_Yk_succ om q hq κ hκ Fs) (LevelPolynomialLift om q (κ + 1) Fs Fb) (LevelPolynomialLift om q κ Fs Fb) Fb.natDegree
      (fun n => coefficientwiseWittLift om q (κ + 1) (Fb.coeff n)) (coeff_liftedBivariatePoly om q (κ + 1) Fs Fb)
      (fun n => by rw [coeff_liftedBivariatePoly, teichmullerPolyLift_map_reduction]) (by rw [hFb.coeff_natDegree, teichmullerPolyLift_one])
      (fun n hn => by rw [coeff_eq_zero_of_natDegree_lt hn, teichmullerPolyLift_zero]) r hr.1 hy ht

end ReductionFiltrationProof
end G
end PadicSections
