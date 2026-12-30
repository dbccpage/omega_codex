import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem closure_frobenius_range_union_eq_top {M : Type} [Field M] (p : ℕ) [Fact p.Prime] [CharP M p] (t y : M)
    (ht : Subfield.closure (((frobenius M p).fieldRange : Set M) ∪ {t}) = ⊤)
    (hy : ¬ ∃ w : M, w ^ p = y) :
    Subfield.closure (((frobenius M p).fieldRange : Set M) ∪ {y}) = ⊤ := by
  set Pf : Subfield M := (frobenius M p).fieldRange with hPf
  have hmem : ∀ z : M, z ^ p ∈ Pf := fun z => ⟨z, rfl⟩
  have hrange : Set.range (algebraMap Pf M) = (Pf : Set M) := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact b
    · intro h; exact ⟨⟨z, h⟩, rfl⟩
  have hcl : ∀ z : M, (IntermediateField.adjoin Pf {z}).toSubfield =
      Subfield.closure ((Pf : Set M) ∪ {z}) := by
    intro z
    rw [IntermediateField.adjoin_toSubfield, hrange]
  have hA : IntermediateField.adjoin Pf {t} = ⊤ := by
    apply IntermediateField.toSubfield_injective
    rw [hcl, ht]
    rfl
  have hint : ∀ z : M, IsIntegral Pf z := by
    intro z
    refine ⟨X ^ p - C ⟨z ^ p, hmem z⟩, ?_, ?_⟩
    · exact monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
      exact sub_eq_zero.2 rfl
  have : CharP Pf p := inferInstance
  have : ExpChar Pf p := ExpChar.prime (Fact.out : p.Prime)
  have hfdA : FiniteDimensional Pf (IntermediateField.adjoin Pf {t}) :=
    IntermediateField.adjoin.finiteDimensional (hint t)
  rw [hA] at hfdA
  have hpi : IsPurelyInseparable Pf M := by
    rw [isPurelyInseparable_iff_pow_mem Pf p]
    exact fun z => ⟨1, by simpa using (⟨⟨z ^ p, hmem z⟩, rfl⟩ : z ^ p ∈ (algebraMap Pf M).range)⟩
  have hdegM : Module.finrank Pf (⊤ : IntermediateField Pf M) ≤ p := by
    rw [← hA, IntermediateField.adjoin.finrank (hint t)]
    have hd : minpoly Pf t ∣ X ^ p - C ⟨t ^ p, hmem t⟩ := minpoly.dvd _ _ (by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.2 rfl)
    have h0 : (X ^ p - C ⟨t ^ p, hmem t⟩ : Pf[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero).ne_zero
    calc (minpoly Pf t).natDegree ≤ (X ^ p - C ⟨t ^ p, hmem t⟩ : Pf[X]).natDegree :=
          natDegree_le_of_dvd hd h0
      _ = p := natDegree_X_pow_sub_C
  have hdegB : p ≤ Module.finrank Pf (IntermediateField.adjoin Pf {y}) := by
    rw [IntermediateField.adjoin.finrank (hint y),
      IsPurelyInseparable.minpoly_natDegree_eq' (K := Pf) p y]
    have hne : IsPurelyInseparable.elemExponent Pf y ≠ 0 := by
      intro h0
      have h1 : (minpoly Pf y).natDegree = 1 := by
        rw [IsPurelyInseparable.minpoly_natDegree_eq' (K := Pf) p y, h0, pow_zero]
      obtain ⟨⟨c, w, rfl⟩, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
      exact hy ⟨w, hc⟩
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ IsPurelyInseparable.elemExponent Pf y :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.one_le_iff_ne_zero.2 hne)
  have hB : IntermediateField.adjoin Pf {y} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_le le_top (le_trans hdegM hdegB)
  rw [← hcl, hB]
  rfl

theorem isSeparable_adjoin_of_not_pth_power {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (hF : B.IsFunField k M) (y : M) (hy : Transcendental k y)
    (hnp : ¬ ∃ w : M, w ^ p = y) : Algebra.IsSeparable (IntermediateField.adjoin k {y}) M := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have : ExpChar k p := ExpChar.prime (Fact.out : p.Prime)
  have : Algebra.EssFiniteType k M := by
    have := (IntermediateField.essFiniteType_iff (K := (⊤ : IntermediateField k M))).2 hF.1
    exact .of_surjective IntermediateField.topEquiv.toAlgHom IntermediateField.topEquiv.surjective
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k M
  have hcard : s.card = 1 := by
    have h1 := hs.cardinalMk_eq_trdeg
    rw [trdeg_eq_one_of_isFunField₂ hF, Cardinal.mk_fintype, Fintype.card_coe] at h1
    exact_mod_cast h1
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hcard
  rw [Finset.coe_singleton] at hsep
  have : ExpChar (IntermediateField.adjoin k {t}) p :=
    expChar_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {t})).injective p
  have hT : IntermediateField.adjoin (IntermediateField.adjoin k {t})
      ((· ^ p) '' (Set.univ : Set M)) = ⊤ := by
    rw [← IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable'
      (F := IntermediateField.adjoin k {t}) (E := M) Set.univ p, IntermediateField.adjoin_univ]
  set Pf : Subfield M := (frobenius M p).fieldRange with hPf
  have hconstMem : ∀ c : k, algebraMap k M c ∈ Pf := by
    intro c
    obtain ⟨d, hd⟩ := surjective_frobenius k p c
    refine ⟨algebraMap k M d, ?_⟩
    rw [frobenius_def] at hd ⊢
    rw [← map_pow, hd]
  have ht : Subfield.closure ((Pf : Set M) ∪ {t}) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (IntermediateField.adjoin (IntermediateField.adjoin k {t})
        ((· ^ p) '' (Set.univ : Set M))).toSubfield := by rw [hT]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    refine (Subfield.closure_le.2 ?_) hz
    rintro w (⟨f, rfl⟩ | ⟨v, -, rfl⟩)
    · have hf : (f : M) ∈ (IntermediateField.adjoin k {t}).toSubfield := f.2
      rw [IntermediateField.adjoin_toSubfield] at hf
      refine Subfield.closure_mono (Set.union_subset_union ?_ le_rfl) hf
      rintro _ ⟨c, rfl⟩
      exact hconstMem c
    · exact Subfield.subset_closure (Or.inl ⟨v, rfl⟩)
  have hgen := closure_frobenius_range_union_eq_top p t y ht hnp
  have hE : IntermediateField.adjoin (IntermediateField.adjoin k {y})
      ((· ^ p) '' (Set.univ : Set M)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure ((Pf : Set M) ∪ {y}) := by rw [hgen]; trivial
    have hsub : ((Pf : Set M) ∪ {y}) ⊆ ((IntermediateField.adjoin (IntermediateField.adjoin k {y})
        ((· ^ p) '' (Set.univ : Set M))).toSubfield : Set M) := by
      rintro w (⟨v, rfl⟩ | hw)
      · exact IntermediateField.subset_adjoin _ _ ⟨v, trivial, rfl⟩
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        exact IntermediateField.algebraMap_mem _ (IntermediateField.AdjoinSimple.gen k w)
    exact (Subfield.closure_le.2 hsub) hz
  have := finiteDimensional_adjoin_of_transcendental₃ hF y hy
  have : ExpChar (IntermediateField.adjoin k {y}) p :=
    expChar_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {y})).injective p
  exact isSeparable_of_adjoin_pow_image_eq_top p hE

end KummerReductionSourceData
end G
end PadicSections
