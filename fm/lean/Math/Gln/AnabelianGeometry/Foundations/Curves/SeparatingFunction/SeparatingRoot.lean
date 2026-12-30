import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.Lemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.InseparableDegreeBound

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField PadicSections.G.KummerReductionSourceData

namespace GrdNineDSep

theorem isSeparable_adjoin_of_not_pth_power₂ {k M : Type} [Field k] [Field M] [Algebra k M] [PerfectField k] (p : ℕ)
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

end GrdNineDSep

theorem grdNineDSep_holds : PowerOfSeparatingElement := by
  classical
  intro p hp k M _ _ _ hk hc hF h hnc
  have : Fact p.Prime := ⟨hp⟩
  have : PerfectField k := inferInstance
  have htr : Transcendental k h := fun ha => hnc (hF.2.2 h ha)
  set D := Module.finrank (IntermediateField.adjoin k {h}) M
  let P : ℕ → Prop := fun b => ∃ z : M, z ^ (p ^ b) = h
  have hP0 : P (Nat.findGreatest P D) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le D) ⟨h, by simp⟩
  obtain ⟨y, hy⟩ := hP0
  have hytr : Transcendental k y := fun ha => htr (hy ▸ ha.pow _)
  have hnp : ¬ ∃ w : M, w ^ p = y := by
    rintro ⟨w, rfl⟩
    have hP1 : P (Nat.findGreatest P D + 1) := ⟨w, by rw [pow_succ', pow_mul]; exact hy⟩
    have hlt := lt_finrank_adjoin_of_pow_pow_eq hF h htr p hp.one_lt _ w (by rw [pow_succ', pow_mul]; exact hy)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt.le hP1
  exact ⟨Nat.findGreatest P D, y, hy, hytr, GrdNineDSep.isSeparable_adjoin_of_not_pth_power₂ p hF y hytr hnp⟩

end G
end PadicSections
