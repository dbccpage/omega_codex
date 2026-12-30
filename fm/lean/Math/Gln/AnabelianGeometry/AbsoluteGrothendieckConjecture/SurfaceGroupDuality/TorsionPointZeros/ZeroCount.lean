import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.FibreBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.RootsOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.MinimalWeight

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial Classical

theorem card_nthRootsFinset_prime_pow_le (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (nthRootsFinset (p ^ k) (1 : ℂ_[p])).card ≤ p ^ k := by
  unfold nthRootsFinset
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

theorem not_hasSum_zero_of_no_variables (p : ℕ) [Fact p.Prime] (f : (Fin 0 →₀ ℕ) → ℂ_[p]) (m0 : Fin 0 →₀ ℕ) (hf0 : f m0 ≠ 0)
    (ζ : Fin 0 → ℂ_[p]) (hs : HasSum (fun m : Fin 0 →₀ ℕ => f m * ∏ i : Fin 0, (ζ i - 1) ^ m i) 0) : False := by
  have h1 := hasSum_fintype (fun m : Fin 0 →₀ ℕ => f m * ∏ i : Fin 0, (ζ i - 1) ^ m i)
  rw [Fintype.sum_unique] at h1
  have h2 := h1.unique hs
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h2
  exact hf0 (by rw [Subsingleton.elim m0 default]; exact h2)

theorem card_piFinset_nthRoots_le_pow_pred (p : ℕ) [Fact p.Prime] (k d : ℕ) (i0 : Fin d) :
    (Fintype.piFinset fun i : Fin d => if i = i0 then ({1} : Finset ℂ_[p])
      else nthRootsFinset (p ^ k) (1 : ℂ_[p])).card ≤ (p ^ k) ^ (d - 1) := by
  classical
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), if_pos rfl,
    Finset.card_singleton, one_mul]
  have h := Finset.prod_le_pow_card (Finset.univ.erase i0)
    (fun i : Fin d => (if i = i0 then ({1} : Finset ℂ_[p]) else nthRootsFinset (p ^ k) (1 : ℂ_[p])).card)
    (p ^ k) (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]; exact card_nthRootsFinset_prime_pow_le p k)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
