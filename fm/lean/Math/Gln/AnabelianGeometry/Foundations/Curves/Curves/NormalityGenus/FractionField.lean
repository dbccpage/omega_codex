import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.IntegrallyClosed

noncomputable section

namespace PadicSections
namespace V

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}

theorem isFractionRing_adjoin_of_adjoin_eq_top₂ (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    IsFractionRing (Algebra.adjoin K (insert x (Set.range om))) F := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin K (insert x (Set.range om)) := by rw [hg]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩

theorem linearIndependent_pow_of_tableMonomial (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hi : LinearIndependent K (TableMonomial x om)) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := hi.comp (fun n : ℕ => ((n, 0) : ℕ × Fin (m + 1))) (fun a b h => by simpa using h)
  convert this using 1
  funext n
  simp [TableMonomial, hr.1]

theorem transcendental_of_linearIndependent_tableMonomial (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hi : LinearIndependent K (TableMonomial x om)) : Transcendental K x := by
  rw [transcendental_iff]
  intro p hp
  rw [Polynomial.aeval_eq_sum_range] at hp
  have hli : LinearIndependent K (fun n : ℕ => x ^ n) := linearIndependent_pow_of_tableMonomial hr hi
  rw [linearIndependent_iff'] at hli
  have h := hli (Finset.range (p.natDegree + 1)) p.coeff hp
  exact Polynomial.leadingCoeff_eq_zero.1 (h _ (Finset.self_mem_range_succ _))

theorem mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₄ [IsAlgClosed K] (a : F) (ha : IsAlgebraic K a) :
    a ∈ Set.range (algebraMap K F) := by
  have := minpoly.mem_range_of_degree_eq_one K a
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral))
  exact RingHom.mem_range.1 this

theorem fg_top_of_adjoin_insert_range_eq_top (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    (⊤ : IntermediateField K F).FG := by
  classical
  refine ⟨insert x (Finset.univ.image om), ?_⟩
  rw [← hg]
  congr 1
  simp [Set.image_univ]

end

end V
end PadicSections
