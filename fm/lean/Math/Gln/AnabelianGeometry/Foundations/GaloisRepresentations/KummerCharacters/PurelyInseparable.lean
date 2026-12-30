import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Hilbert90

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Polynomial in
theorem exists_pow_expChar_mem_of_fixed {K : Type} [Field K] (F : IntermediateField K (HE.Cl K)) (x : HE.Cl K)
    (hx : ∀ g ∈ F.fixingSubgroup, g x = x) : ∃ n : ℕ, x ^ (ringExpChar F) ^ n ∈ F := by
  have hint : IsIntegral F x := (Algebra.IsIntegral.isIntegral (R := K) x).tower_top
  have hne : minpoly F x ≠ 0 := minpoly.ne_zero hint
  have huniq : ∀ y ∈ (minpoly F x).aroots (HE.Cl K), y = x := by
    intro y hy
    rw [mem_aroots] at hy
    have hm : minpoly F x = minpoly F y :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy.2 (minpoly.monic hint)
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := HE.Cl K)).1 hm.symm
    have hfix : σ.restrictScalars K ∈ F.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact σ.commutes ⟨a, ha⟩
    have := hx _ hfix
    rw [← hσ]
    exact this
  have hsep : (minpoly F x).natSepDegree = 1 := by
    rw [natSepDegree_eq_of_isAlgClosed (E := HE.Cl K)]
    rw [Finset.card_eq_one]
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => huniq y (Multiset.mem_toFinset.1 hy)⟩⟩
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨hne, minpoly.aeval F x⟩
  obtain ⟨n, hn⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem (ringExpChar F)).1 hsep
  obtain ⟨y, hy⟩ := hn
  exact ⟨n, hy ▸ y.2⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
