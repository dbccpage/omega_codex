import Mathlib

noncomputable section

namespace PadicSections.G.FibreFixedFieldPowers

open Polynomial

theorem fix_pow_each {F N : Type} [Field F] [Field N] [Algebra F N] [Normal F N]
    (q : ℕ) [ExpChar F q] (z : N) (hz : ∀ g : N ≃ₐ[F] N, g z = z) :
    ∃ n : ℕ, z ^ q ^ n ∈ (algebraMap F N).range := by
  classical
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q]
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hspl := Normal.splits (inferInstance : Normal F N) z
  rw [natSepDegree_eq_of_splits _ hspl]
  have hroots : ((minpoly F z).aroots N).toFinset = {z} := by
    ext y
    rw [Multiset.mem_toFinset, Finset.mem_singleton, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      have hmy : minpoly F y = minpoly F z :=
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy (minpoly.monic hint)).symm
      obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := N)).1 hmy
      rw [← hg]
      exact hz g
    · rintro rfl
      exact ⟨minpoly.ne_zero hint, minpoly.aeval F y⟩
  rw [hroots, Finset.card_singleton]

theorem fix_pow {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] [Normal F N]
    (q : ℕ) [ExpChar F q] : ∃ r : ℕ, ∀ z : N, (∀ g : N ≃ₐ[F] N, g z = z) →
      z ^ q ^ r ∈ (algebraMap F N).range := by
  let E : IntermediateField F N := IntermediateField.fixedField ⊤
  have hE : ∀ x : E, ∀ g : N ≃ₐ[F] N, g x.1 = x.1 := fun x g =>
    (IntermediateField.mem_fixedField_iff _ _).1 x.2 g (Subgroup.mem_top g)
  have hpi : IsPurelyInseparable F E := by
    rw [isPurelyInseparable_iff_pow_mem F q]
    intro x
    obtain ⟨n, c, hc⟩ := fix_pow_each q x.1 (hE x)
    exact ⟨n, c, Subtype.ext (by simpa using hc)⟩
  refine ⟨IsPurelyInseparable.exponent F E, fun z hz => ?_⟩
  have hzE : z ∈ E := (IntermediateField.mem_fixedField_iff _ _).2 (fun g _ => hz g)
  obtain ⟨c, hc⟩ := IsPurelyInseparable.exponent_def' F q (⟨z, hzE⟩ : E)
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this

end PadicSections.G.FibreFixedFieldPowers
