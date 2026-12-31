import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.IntermediateFields

noncomputable section
open scoped Classical
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem cardinal_eq_and_eq_one_of_add_eq_succ {a c : Cardinal} {m : ℕ} (h : a + c = ((m + 1 : ℕ) : Cardinal))
    (ha : (m : Cardinal) ≤ a) (hc : 1 ≤ c) : a = (m : Cardinal) ∧ c = 1 := by
  have hfin : a + c < Cardinal.aleph0 := h ▸ Cardinal.nat_lt_aleph0 _
  obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt le_self_add hfin)
  obtain ⟨q, rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt le_add_self hfin)
  norm_cast at h ha hc ⊢
  omega

theorem existsClosedIntermediateTrdeg_holds : existsClosedIntermediateTrdeg := by
  intro k κ _ _ _ _ _ m htr
  have : FaithfulSMul k κ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k κ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k κ
  have hcard : Cardinal.mk s = ((m + 1 : ℕ) : Cardinal) := by rw [hs.cardinalMk_eq_trdeg, htr]
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Cardinal.mk_eq_zero] at hcard
    exact absurd hcard.symm (by exact_mod_cast Nat.succ_ne_zero m)
  obtain ⟨i⟩ := hne
  have hsplit := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hs.1
  set x : s → κ := Subtype.val with hx
  set t : Set κ := x '' ({i}ᶜ) with ht
  let K0 := IntermediateField.adjoin k t
  let E := algebraicClosure K0 κ
  let k'' : IntermediateField k κ := E.restrictScalars k
  have hEc : IsAlgClosed E := (algebraicClosure.isAlgClosure (F := K0) (E := κ)).isAlgClosed
  have hk''c : IsAlgClosed k'' := hEc
  refine ⟨k'', hk''c, ?_⟩
  have hmem : ∀ j : {j // j ≠ i}, x j ∈ k'' := by
    intro j
    show x j ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x j, IntermediateField.subset_adjoin k t ⟨j, j.2, rfl⟩⟩ : K0)
  have hind : AlgebraicIndependent k (fun j : {j // j ≠ i} => (⟨x j, hmem j⟩ : k'')) :=
    AlgebraicIndependent.of_comp (f := k''.val) hsplit.1
  have hm1 : Cardinal.mk {j // j ≠ i} = (m : Cardinal) := by
    have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.nat_lt_aleph0 _)
    have e1 := Cardinal.mk_sum_compl ({i} : Set s)
    rw [hcard, Cardinal.mk_singleton] at e1
    have hfin : Cardinal.mk ↑({i} : Set s)ᶜ < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite _
    obtain ⟨p, hp⟩ := Cardinal.lt_aleph0.mp hfin
    have e2 : Cardinal.mk {j // j ≠ i} = Cardinal.mk ↑({i} : Set s)ᶜ := rfl
    rw [e2, hp]
    rw [hp] at e1
    norm_cast at e1 ⊢
    omega
  have ha : (m : Cardinal) ≤ Algebra.trdeg k k'' := hm1 ▸ hind.cardinalMk_le_trdeg
  have htb : Transcendental k'' (x i) := by
    intro halg
    have h1 : IsAlgebraic E (x i) := halg
    have h2 : IsAlgebraic K0 (x i) := IsAlgebraic.restrictScalars (R := K0) h1
    exact hsplit.2 (IntermediateField.isAlgebraic_adjoin_iff.mp h2)
  have hc : 1 ≤ Algebra.trdeg k'' κ := by
    have hu : AlgebraicIndependent k'' (fun _ : Unit => x i) :=
      (algebraicIndependent_unique_type_iff).mpr htb
    have := hu.cardinalMk_le_trdeg
    rwa [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one] at this
  have : FaithfulSMul k k'' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k k'').injective
  have : FaithfulSMul k'' κ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k'' κ).injective
  have hsum := _root_.trdeg_add_eq (R := k) (S := k'') (A := κ)
  rw [htr] at hsum
  exact cardinal_eq_and_eq_one_of_add_eq_succ hsum ha hc

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
