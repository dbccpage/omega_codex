import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

theorem addValuation_map_finset_prod {N ι : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (s : Finset ι)
    (f : ι → N) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]

theorem galoisValueGroupEq_thm : galoisValueGroupEq := by
  intro N _ p v C K _ _ hC hσ hK z hz
  set n := Module.finrank K N with hn
  have hnpos : 0 < n := Module.finrank_pos
  have hv : v (algebraMap K N (Algebra.norm K z)) = n • v z := by
    rw [Algebra.norm_eq_prod_automorphisms, addValuation_map_finset_prod]
    simp only [hσ, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hne : algebraMap K N (Algebra.norm K z) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap K N).injective]
    exact Algebra.norm_ne_zero_iff.mpr hz
  obtain ⟨c, hcC, hc⟩ := hK _ (Algebra.norm K z).prop hne
  obtain ⟨d, hdC, hd⟩ := hC.1 c hcC n hnpos
  refine ⟨d, hdC, ?_⟩
  have hnd : n • v d = n • v z := by rw [← AddValuation.map_pow, hd, hc]; exact hv
  have hzt : v z ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  have hdt : v d ≠ ⊤ := by
    intro h
    rw [AddValuation.top_iff] at h
    subst h
    rw [zero_pow hnpos.ne'] at hd
    subst hd
    rw [AddValuation.map_zero] at hc
    exact hne ((AddValuation.top_iff v).mp hc.symm)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hdt
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hzt
  rw [← ha, ← hb] at hnd ⊢
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul] at hnd
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  rw [mul_right_inj' this] at hnd
  rw [hnd]

example {N : Type} [Field N] (L : Subfield N) [FiniteDimensional L N] [IsGalois L N] (y : N) :
    FiniteDimensional (IntermediateField.adjoin L {y}).toSubfield N :=
  inferInstanceAs (FiniteDimensional (IntermediateField.adjoin L {y}) N)

example {N : Type} [Field N] (L : Subfield N) [FiniteDimensional L N] [IsGalois L N] (y : N) :
    IsGalois (IntermediateField.adjoin L {y}).toSubfield N :=
  inferInstanceAs (IsGalois (IntermediateField.adjoin L {y}) N)

example {N : Type} [Field N] (L : Subfield N) (E : IntermediateField L N)
    (h : IsPGroup 3 (N ≃ₐ[E] N)) : IsPGroup 3 (N ≃ₐ[E.toSubfield] N) := h

example {N : Type} [Field N] (L : Subfield N) (E : IntermediateField L N) :
    Module.finrank E.toSubfield N = Module.finrank E N := rfl

example {N : Type} [Field N] (F : Type) [Field F] [Algebra F N] (y : N) :
    ((IntermediateField.adjoin F {y} : IntermediateField F N) : Set N) =
      Subfield.closure (Set.range (algebraMap F N) ∪ {y}) := rfl

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
