import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

theorem exists_pow_mem_range_of_forall_fixed {p : ℕ} (hp : p.Prime) {K : Type} [Field K] [CharP K p] (x : HE.Cl K)
    (hx : ∀ g : HE.GK K, g x = x) :
    ∃ n : ℕ, x ^ (p ^ n) ∈ (algebraMap K (HE.Cl K)).range := by
  classical
  have : ExpChar K p := ExpChar.prime hp
  rw [← mem_perfectClosure_iff_pow_mem p, mem_perfectClosure_iff_natSepDegree_eq_one,
    Polynomial.natSepDegree_eq_of_isAlgClosed (E := HE.Cl K)]
  have hint : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hroots : ((minpoly K x).aroots (HE.Cl K)).toFinset = {x} := by
    ext y
    simp only [Multiset.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro hy
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hy
      have hmy : minpoly K y = minpoly K x :=
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy.2 (minpoly.monic hint)).symm
      obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := HE.Cl K)).mp hmy
      rw [← hg]
      exact hx g
    · rintro rfl
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact ⟨(Polynomial.map_ne_zero (minpoly.ne_zero hint)), minpoly.aeval K y⟩
  rw [hroots, Finset.card_singleton]

end G
end PadicSections
