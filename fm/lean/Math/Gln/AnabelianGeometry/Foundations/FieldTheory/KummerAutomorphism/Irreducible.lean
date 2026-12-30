import Mathlib

namespace PadicSections
namespace G
namespace IrreducibleXPowSubC

open Polynomial

theorem irr_of_val {F : Type*} [Field F] (a : F) (n : ℕ) (hn : 0 < n)
    (h : ∀ (d : ℕ) (c : F), 0 < d → d ≤ n → c ^ n = a ^ d → n ∣ d) :
    Irreducible (X ^ n - C a) := by
  have hu : ¬ IsUnit (X ^ n - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn, Nat.cast_eq_zero]
    exact hn.ne'
  obtain ⟨g, hg, hg'⟩ := WfDvdMonoid.exists_irreducible_factor hu (X_pow_sub_C_ne_zero hn a)
  have hle : g.natDegree ≤ n :=
    (natDegree_le_of_dvd hg' (X_pow_sub_C_ne_zero hn a)).trans_eq natDegree_X_pow_sub_C
  have hpos : 0 < g.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)
  suffices hd : g.natDegree = n from (associated_of_dvd_of_natDegree_le hg'
    (X_pow_sub_C_ne_zero hn a) (hd.trans natDegree_X_pow_sub_C.symm).ge).irreducible hg
  have key : (Algebra.norm F (AdjoinRoot.root g)) ^ n = a ^ g.natDegree := by
    have := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hg' (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at this
    rw [← map_pow, this, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
  exact le_antisymm hle (Nat.le_of_dvd hpos (h _ _ hpos hle key))

end IrreducibleXPowSubC
end G
end PadicSections
