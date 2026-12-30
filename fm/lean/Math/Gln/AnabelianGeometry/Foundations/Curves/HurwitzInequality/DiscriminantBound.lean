import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.CoordinateDivisors

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

section A

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

variable [FiniteDimensional F E] {n : ℕ} (bs : Module.Basis (Fin n) F E)
  (hds : Algebra.discr F bs ≠ 0)
include hds

theorem neg_orderAtPlace_le_maxIntegralCoordPoleOrder (P : HPlace k F) (i : Fin n) (z : E) (hz : IsIntegralAtPlace P z)
    (htz : ∀ j, i < j → bs.repr z j = 0) (hnz : bs.repr z i ≠ 0) :
    -OrderAtPlace P (bs.repr z i) ≤ MaxIntegralCoordPoleOrder bs P i :=
  le_csSup (integralCoordPoleOrders_bdd hd hu bs hds P i) ⟨z, hz, htz, hnz, rfl⟩

theorem two_mul_sum_maxPoleOrder_le_orderAtPlace_discr (P : HPlace k F) :
    2 * ∑ i, MaxIntegralCoordPoleOrder bs P i ≤ OrderAtPlace P (Algebra.discr F bs) := by
  have hm : ∀ i, ∃ z : E, IsIntegralAtPlace P z ∧ (∀ j, i < j → bs.repr z j = 0) ∧
      bs.repr z i ≠ 0 ∧ MaxIntegralCoordPoleOrder bs P i = -OrderAtPlace P (bs.repr z i) :=
    fun i => Int.csSup_mem (integralCoordPoleOrders_ne hd hu bs P i) (integralCoordPoleOrders_bdd hd hu bs hds P i)
  choose z hz htz hnz ha using hm
  have hkey := key_zero_le_order_sum_add_order_discr hd hu bs P z hz htz hnz hds
  rw [Finset.sum_congr rfl fun i _ => ha i, Finset.sum_neg_distrib]
  linarith

theorem maxIntegralCoordPoleOrder_eq_zero (P : HPlace k F) (hint : ∀ j, IsIntegralAtPlace P (bs j))
    (hod : OrderAtPlace P (Algebra.discr F bs) = 0) (i : Fin n) : MaxIntegralCoordPoleOrder bs P i = 0 := by
  have hnn : ∀ j, 0 ≤ MaxIntegralCoordPoleOrder bs P j := fun j => by
    have h := neg_orderAtPlace_le_maxIntegralCoordPoleOrder hd hu bs hds P j (bs j) (hint j)
      (fun j' hj' => by rw [bs.repr_self, Finsupp.single_apply, if_neg (ne_of_lt hj')])
      (by rw [bs.repr_self, Finsupp.single_apply, if_pos rfl]; exact one_ne_zero)
    rw [bs.repr_self, Finsupp.single_apply, if_pos rfl, orderAtPlace_one hu] at h
    simpa using h
  have hs := two_mul_sum_maxPoleOrder_le_orderAtPlace_discr hd hu bs hds P
  rw [hod] at hs
  have h0 : ∑ j, MaxIntegralCoordPoleOrder bs P j = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => hnn j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 h0 i (Finset.mem_univ i)

theorem finite_support_maxIntegralCoordPoleOrder (i : Fin n) : (Function.support fun P : HPlace k F => MaxIntegralCoordPoleOrder bs P i).Finite := by
  obtain ⟨Dd, hDd⟩ := hd _ hds
  refine ((Set.finite_iUnion fun j => fin_not_int hd hu (bs j)).union
    Dd.support.finite_toSet).subset fun P hP => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe,
    Finsupp.mem_support_iff, not_or, not_exists, not_not] at hc
  apply hP
  exact maxIntegralCoordPoleOrder_eq_zero hd hu bs hds P hc.1 (by rw [orderAtPlace_eq hu hDd]; exact hc.2) i

end A

theorem exists_divisors_bound_integral_coords [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) :
    ∃ (n : ℕ) (bs : Module.Basis (Fin n) F E) (A : Fin n → HDiv k F) (Dd : HDiv k F),
      n = Module.finrank F E ∧ Dd ∈ Prin k F ∧ (∀ P, 2 * ∑ i, A i P ≤ Dd P) ∧
      ∀ i P z, IsIntegralAtPlace P z → (∀ j, i < j → bs.repr z j = 0) → bs.repr z i ≠ 0 →
        -OrderAtPlace P (bs.repr z i) ≤ A i P := by
  let bs := Module.finBasis F E
  have hds : Algebra.discr F bs ≠ 0 := Algebra.discr_not_zero_of_basis F bs
  obtain ⟨Dd, hDd⟩ := hd _ hds
  refine ⟨_, bs, fun i => Finsupp.ofSupportFinite _ (finite_support_maxIntegralCoordPoleOrder hd hu bs hds i), Dd, rfl,
    ⟨_, hds, hDd⟩, fun P => ?_, fun i P z hz htz hnz => ?_⟩
  · have := two_mul_sum_maxPoleOrder_le_orderAtPlace_discr hd hu bs hds P
    rw [orderAtPlace_eq hu hDd] at this
    simpa [Finsupp.ofSupportFinite_coe] using this
  · have := neg_orderAtPlace_le_maxIntegralCoordPoleOrder hd hu bs hds P i z hz htz hnz
    simpa [Finsupp.ofSupportFinite_coe] using this

end G
end PadicSections
