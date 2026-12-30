import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ResiduePart02

noncomputable section

namespace PadicSections
namespace G
namespace ActExA

open Polynomial KummerReductionSourceData WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem fixed_in [Finite k] {L : Type} [Field L] [Algebra k L] (q : ℕ) (hq : q = Nat.card k)
    (x : L) (hx : x ^ q = x) : ∃ a : k, algebraMap k L a = x := by
  classical
  let _ := Fintype.ofFinite k
  have hq' : q = Fintype.card k := by rw [hq, Nat.card_eq_fintype_card]
  have h1 : 1 < q := by rw [hq']; exact Fintype.one_lt_card
  have hP : (X ^ q - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ h1
  have hdeg : (X ^ q - X : L[X]).natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq _ h1
  set S := (X ^ q - X : L[X]).roots.toFinset with hS
  have himg : Finset.univ.image (algebraMap k L) ⊆ S := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hS, Multiset.mem_toFinset, mem_roots hP]
    simp [← map_pow, hq', FiniteField.pow_card]
  have hc1 : S.card ≤ q := by
    calc S.card ≤ Multiset.card (X ^ q - X : L[X]).roots := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = q := hdeg
  have hc2 : (Finset.univ.image (algebraMap k L)).card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap k L).injective, Finset.card_univ, hq']
  have heq := Finset.eq_of_subset_of_card_le himg (by omega)
  have hxS : x ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hP]
    simp [hx]
  rw [← heq] at hxS
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxS
  exact ⟨a, ha⟩

theorem const_range [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k)
    {L : Type} [Field L] [Algebra k L] (φ : TeichmullerWittSubring k om q →+* L) (hp : φ (p : TeichmullerWittSubring k om q) = 0)
    (ht : ∀ a, φ (tk om q a) = algebraMap k L a) (w : TeichmullerWittSubring k om q) :
    φ w ∈ (algebraMap k L).range := by
  obtain ⟨y, hy⟩ := w
  have key : ∀ (x : PadicAlgCl p) (hx : x ∈ Subring.closure
      ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ om.om '' {x | x ^ q = x})),
      φ (⟨x, hx⟩ : TeichmullerWittSubring k om q) ∈ (algebraMap k L).range := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, -, rfl⟩ | ⟨t, ht', rfl⟩
      · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
        rw [PadicInt.maximalIdeal_eq_span_p] at hn
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
        have hz : z = n + c * p := by rw [hc]; ring
        have hmem : ((c : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om q :=
          Subring.subset_closure (Or.inl ⟨c, trivial, rfl⟩)
        have e : (⟨((z : ℚ_[p]) : PadicAlgCl p),
            Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ : TeichmullerWittSubring k om q) =
            (n : TeichmullerWittSubring k om q) + (p : TeichmullerWittSubring k om q) * ⟨_, hmem⟩ := by
          apply Subtype.ext
          have := WResF.padicAlgCl_coe_natCast_add_mul p n c
          rw [← hz] at this
          refine Eq.trans this ?_
          simp
        rw [e, map_add, map_mul, hp, zero_mul, add_zero, map_natCast]
        exact ⟨n, map_natCast _ _⟩
      · obtain ⟨a, rfl⟩ := fixed_in q hq t ht'
        have e : (⟨om.om (algebraMap k (AlgebraicClosure k) a),
            Subring.subset_closure (Or.inr ⟨_, ht', rfl⟩)⟩ : TeichmullerWittSubring k om q) = tk om q a :=
          Subtype.ext (TeichmullerLiftPowers.coe_teichmullerLift om q hq a).symm
        rw [e, ht]
        exact ⟨a, rfl⟩
    | zero => exact ⟨0, by rw [map_zero]; exact (map_zero φ).symm⟩
    | one => exact ⟨1, by rw [map_one]; exact (map_one φ).symm⟩
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, Subring.add_mem _ hx hy⟩ : TeichmullerWittSubring k om q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add]; exact Subring.add_mem _ ihx ihy
    | neg x hx ih =>
      have e : (⟨-x, Subring.neg_mem _ hx⟩ : TeichmullerWittSubring k om q) = -⟨x, hx⟩ := rfl
      rw [e, map_neg]; exact Subring.neg_mem _ ih
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, Subring.mul_mem _ hx hy⟩ : TeichmullerWittSubring k om q) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e, map_mul]; exact Subring.mul_mem _ ihx ihy
  exact key y hy

end ActExA
end G
end PadicSections
