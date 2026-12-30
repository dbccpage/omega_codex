import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.BoundedDenominators

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_smul_basis_isIntegralAtPlace [FiniteDimensional F E] {n : ℕ} (bs : Module.Basis (Fin n) F E)
    (P : HPlace k F) : ∃ y : F, y ≠ 0 ∧ y ∈ P.1 ∧ ∀ j, IsIntegralAtPlace P (y • bs j) := by
  classical
  let _ := PlaceRingAlgebra (E := E) P
  have : IsScalarTower P.1 F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples P.1 F (Finset.univ.image bs)
  refine ⟨(y : F), fun h => hy0 (Subtype.ext h), y.2, fun j => ?_⟩
  have h1 := hy (bs j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have he : (y • bs j : E) = (y : F) • bs j := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
  rw [he] at h1
  exact h1

theorem int_of_coeff [FiniteDimensional F E] (P : HPlace k F) (x : E)
    (h : ∀ m, (minpoly F x).coeff m ∈ P.1) : IsIntegralAtPlace P x := by
  let _ := PlaceRingAlgebra (E := E) P
  have hl : minpoly F x ∈ Polynomial.lifts (algebraMap P.1 F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun m => ⟨⟨_, h m⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl
    (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  refine ⟨q, hqm, ?_⟩
  have : (algebraMap P.1 E) = (algebraMap F E).comp (algebraMap P.1 F) := rfl
  rw [this, ← Polynomial.eval₂_map, hq]
  exact minpoly.aeval F x

section Fin

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

theorem fin_not_mem (c : F) : {P : HPlace k F | c ∉ P.1}.Finite := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨D, hD⟩ := hd c hc
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hP
  rw [mem_place_iff_orderAtPlace_nonneg hd hu hc, orderAtPlace_eq hu hD, h0]

theorem fin_not_int [FiniteDimensional F E] (x : E) :
    {P : HPlace k F | ¬ IsIntegralAtPlace P x}.Finite := by
  refine ((minpoly F x).support.finite_toSet.biUnion
    fun m _ => fin_not_mem hd hu ((minpoly F x).coeff m)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
  by_contra hc
  push Not at hc
  apply hP
  refine int_of_coeff P x fun m => ?_
  by_cases hm : m ∈ (minpoly F x).support
  · exact hc m hm
  · rw [Polynomial.notMem_support_iff.1 hm]; exact P.1.zero_mem

end Fin

def IntegralCoordPoleOrders {n : ℕ} (bs : Module.Basis (Fin n) F E) (P : HPlace k F) (i : Fin n) : Set ℤ :=
  {m | ∃ z : E, IsIntegralAtPlace P z ∧ (∀ j, i < j → bs.repr z j = 0) ∧ bs.repr z i ≠ 0 ∧
    m = -OrderAtPlace P (bs.repr z i)}

def MaxIntegralCoordPoleOrder {n : ℕ} (bs : Module.Basis (Fin n) F E) (P : HPlace k F) (i : Fin n) : ℤ :=
  sSup (IntegralCoordPoleOrders bs P i)

theorem repr_smul_basis_apply {n : ℕ} (bs : Module.Basis (Fin n) F E) (y : F) (i j : Fin n) :
    bs.repr (y • bs i) j = if i = j then y else 0 := by
  rw [map_smul, bs.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp

section Bd

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

theorem integralCoordPoleOrders_ne [FiniteDimensional F E] {n : ℕ} (bs : Module.Basis (Fin n) F E)
    (P : HPlace k F) (i : Fin n) : (IntegralCoordPoleOrders bs P i).Nonempty := by
  obtain ⟨y, hy0, -, hy⟩ := exists_smul_basis_isIntegralAtPlace bs P
  refine ⟨_, y • bs i, hy i, fun j hj => ?_, ?_, rfl⟩
  · rw [repr_smul_basis_apply, if_neg (ne_of_lt hj)]
  · rw [repr_smul_basis_apply, if_pos rfl]; exact hy0

theorem integralCoordPoleOrders_bdd [FiniteDimensional F E] {n : ℕ} (bs : Module.Basis (Fin n) F E)
    (hds : Algebra.discr F bs ≠ 0) (P : HPlace k F) (i : Fin n) :
    BddAbove (IntegralCoordPoleOrders bs P i) := by
  classical
  obtain ⟨y, hy0, hyP, hy⟩ := exists_smul_basis_isIntegralAtPlace bs P
  have hoy : 0 ≤ OrderAtPlace P y := (mem_place_iff_orderAtPlace_nonneg hd hu hy0 P).1 hyP
  refine ⟨(n : ℤ) * OrderAtPlace P y + |OrderAtPlace P (Algebra.discr F bs)|, ?_⟩
  rintro m ⟨z, hz, htz, hnz, rfl⟩
  let b : Fin n → E := Function.update (fun j => y • bs j) i z
  have hbi : b i = z := Function.update_self _ _ _
  have hbj : ∀ j, j ≠ i → b j = y • bs j := fun j hj => Function.update_of_ne hj _ _
  have hkey := key_zero_le_order_sum_add_order_discr hd hu bs P b
    (fun j => by
      by_cases hj : j = i
      · subst hj; rw [hbi]; exact hz
      · rw [hbj j hj]; exact hy j)
    (fun j j' hjj' => by
      by_cases hj : j = i
      · subst hj; rw [hbi]; exact htz j' hjj'
      · rw [hbj j hj, repr_smul_basis_apply, if_neg (ne_of_lt hjj')])
    (fun j => by
      by_cases hj : j = i
      · subst hj; rw [hbi]; exact hnz
      · rw [hbj j hj, repr_smul_basis_apply, if_pos rfl]; exact hy0)
    hds
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hbi] at hkey
  have hs : ∑ j ∈ Finset.univ.erase i, OrderAtPlace P (bs.repr (b j) j) =
      ∑ j ∈ Finset.univ.erase i, OrderAtPlace P y := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hbj j (Finset.ne_of_mem_erase hj), repr_smul_basis_apply, if_pos rfl]
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hkey
  have hc : ((n - 1 : ℕ) : ℤ) ≤ n := Nat.cast_le.2 (Nat.sub_le _ _)
  have hab := le_abs_self (OrderAtPlace P (Algebra.discr F bs))
  have h1 := mul_le_mul_of_nonneg_right hc hoy
  have h2 := abs_nonneg (OrderAtPlace P (Algebra.discr F bs))
  linarith

end Bd

end G
end PadicSections
