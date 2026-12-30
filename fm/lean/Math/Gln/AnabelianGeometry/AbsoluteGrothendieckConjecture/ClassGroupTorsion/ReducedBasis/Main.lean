import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.RiemannRochGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.LocalRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus gen)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_linearIndepOn_riemannRochDim_le (j : ℕ) : ∃ (s : Finset F) (d : F → ℕ), LinearIndepOn (RatFunc k) id (s : Set F) ∧
    (∀ y ∈ s, y ∈ LL ((d y : ℤ) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) ∧
    dm k (LL (((j : ℤ) - 1) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) + ∑ y ∈ s, d y ≤
      j * s.card ∧
    dm k (LL (((j : ℤ) - 1) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) ≤
      dm k (LL (((j : ℤ) - 1 - 1) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) + s.card := by
  classical
  set B := C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X) with hB
  induction j with
  | zero =>
    have h : dm k (LL ((((0 : ℕ) : ℤ) - 1) • B)) = 0 := C.dim_riemannRochSpace_eq_zero_of_deg_neg (by
      have := lo_deg_pos (C.trans_X (k := k) (F := F))
      rw [C.deg_smul, hB]; omega)
    exact ⟨∅, fun _ => 0, by simp, by simp, by rw [h]; simp, by rw [h]; simp⟩
  | succ j ih =>
    obtain ⟨s, d, h1, h2, h3, -⟩ := ih
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_linearIndepOn_id_extension h1
      (t := (s : Set F) ∪ LL ((j : ℤ) • B)) Set.subset_union_left
    have hfin : t.Finite := LinearIndependent.setFinite ht4
    lift t to Finset F using hfin
    have hst : s ⊆ t := Finset.coe_subset.1 ht2
    have h4 := reducedBasis_key (j : ℤ) t (Set.subset_union_right.trans ht3)
    have e : ((j + 1 : ℕ) : ℤ) - 1 = j := by omega
    rw [e]
    refine ⟨t, fun y => if y ∈ s then d y else j, ht4, fun y hy => ?_, ?_, h4⟩
    · by_cases h : y ∈ s
      · simp only [if_pos h]; exact h2 y h
      · simp only [if_neg h]; exact (ht1 hy).resolve_left h
    · rw [← Finset.sum_sdiff hst,
        Finset.sum_congr rfl fun y hy => if_neg (Finset.mem_sdiff.1 hy).2,
        Finset.sum_congr rfl fun y hy => if_pos hy, Finset.sum_const, smul_eq_mul]
      have h5 := Finset.card_sdiff_add_card_eq_card hst
      rw [← hB] at h4
      nlinarith

variable (p : ℕ) [Fact p.Prime] (k) [CharZero k] (M : Type) [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem nb : AdaptedBasisExists₂ k M := by
  obtain ⟨s, d, h1, h2, h3, h4⟩ := exists_linearIndepOn_riemannRochDim_le (k := k) (F := M) (2 * gen k M + 2)
  set x := algebraMap (RatFunc k) M RatFunc.X with hx
  have hx0 : x ≠ 0 := C.ne_zero_of_transcendental₄ C.trans_X
  have hN : deg (C.poleDivisor₇ k x) = Module.finrank (RatFunc k) M := deg_poleDivisor_X_eq_finrank
  have hN0 : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  have hγ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (k := k) (F := M)
  have hr : ∀ j : ℤ, 2 * (gen k M : ℤ) ≤ j → (dm k (LL (j • C.poleDivisor₇ k x)) : ℤ) =
      j * Module.finrank (RatFunc k) M + 1 - gen k M := fun j hj => by
    rw [C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (by rw [C.deg_smul, hN]; nlinarith), C.deg_smul, hN]
  have h5 := hr (((2 * gen k M + 2 : ℕ) : ℤ) - 1) (by omega)
  have h6 := hr (((2 * gen k M + 2 : ℕ) : ℤ) - 1 - 1) (by omega)
  push_cast at h5 h6
  have h7 : s.card ≤ Module.finrank (RatFunc k) M := by
    simpa using LinearIndependent.fintype_card_le_finrank h1
  have h8 : s.card = Module.finrank (RatFunc k) M := by
    zify at h4 h7 ⊢
    rw [h5, h6] at h4
    linarith
  let e := s.equivFinOfCardEq h8
  refine ⟨fun i => e.symm i, fun i => d (e.symm i), h1.comp e.symm e.symm.injective, ?_, fun i => ?_⟩
  · rw [Equiv.sum_comp e.symm fun y => d y, Finset.sum_coe_sort s d]
    zify at h3 ⊢
    rw [h5, h8] at h3
    linarith
  · have h0 : (e.symm i : M) ≠ 0 := h1.ne_zero (e.symm i).2
    have h9 := (h2 _ (e.symm i).2).resolve_left h0
    refine ⟨integral_of_forall_place_mem fun V hV => ?_, integral_of_forall_place_mem fun V hV => ?_⟩
    · have a := h9 V
      replace hV : 0 ≤ ord V x := (C.mem_iff_ord V _).1 hV
      rw [C.mem_iff_ord]
      rw [Finsupp.smul_apply, C.poleDivisor_apply₅, max_eq_left (by omega)] at a
      simpa using a
    · have a := h9 V
      replace hV : 0 ≤ ord V x⁻¹ := (C.mem_iff_ord V _).1 hV
      rw [C.mem_iff_ord, ← hx]
      rw [C.ord_inv] at hV
      rw [Finsupp.smul_apply, C.poleDivisor_apply₅, max_eq_right hV, smul_eq_mul] at a
      rw [C.ord_div V h0 (pow_ne_zero _ hx0), C.ord_pow]
      linarith

theorem lo : EigenbasisWeightCount p k M := fun _ _ hw hf hp => lo_main p hw hf hp
end
end AbsoluteGrothendieck.ClassGroupPTorsion
