import Mathlib

namespace PadicSections
namespace G

open Multiplicative

theorem zpow_conj_mem_of_pow_conj_mem {G : Type} [Group G] (N : Subgroup G) (s0 t : G) (l : ℕ) (hl : 0 < l)
    (hsl : s0 ^ l ∈ N) (hc : ∀ r : ℕ, r < l → s0 ^ r * t * (s0 ^ r)⁻¹ ∈ N) (m : ℤ) :
    s0 ^ m * t * s0 ^ (-m) ∈ N := by
  have hl' : (0:ℤ) < l := by exact_mod_cast hl
  set q := m / l
  set r := (m % l).toNat with hr
  have hr0 : ((r : ℕ) : ℤ) = m % l := Int.toNat_of_nonneg (Int.emod_nonneg _ hl'.ne')
  have hrl : r < l := by
    have := Int.emod_lt_of_pos m hl'
    omega
  have hm : m = l * q + (r : ℤ) := by rw [hr0]; exact (Int.mul_ediv_add_emod m l).symm
  have hq : (s0 ^ l) ^ q ∈ N := N.zpow_mem hsl q
  have key : s0 ^ m * t * s0 ^ (-m) = (s0 ^ l) ^ q * (s0 ^ r * t * (s0 ^ r)⁻¹) * ((s0 ^ l) ^ q)⁻¹ := by
    rw [hm]; group
  rw [key]
  exact N.mul_mem (N.mul_mem hq (hc r hrl)) (N.inv_mem hq)

end G
end PadicSections
