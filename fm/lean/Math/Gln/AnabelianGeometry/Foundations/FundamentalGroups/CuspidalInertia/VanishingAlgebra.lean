import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem map_pow_eq_one_of_card_eigen_dvd {X M : Type} [CommGroup X] [Finite X] [CommGroup M] (T : X →* X)
    (ev : X →* M) (Q N : ℕ) (hev : ∀ a, ev (T a) = ev a ^ Q)
    (hcard : Nat.card {a // T a = a ^ Q} ∣ N) : ∀ a, ev a ^ N = 1 := by
  let ψ : X →* X := T * (powMonoidHom Q)⁻¹
  have hψ : ∀ a, ψ a = T a * (a ^ Q)⁻¹ := fun a => rfl
  have hker : Nat.card ψ.ker = Nat.card {a // T a = a ^ Q} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun a => by
      rw [MonoidHom.mem_ker, hψ, mul_inv_eq_one]
  have hrange : ψ.range ≤ ev.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, hψ, map_mul, map_inv, hev, map_pow, mul_inv_cancel]
  have hidx : ψ.range.index = Nat.card ψ.ker := by
    have h1 := ψ.range.card_mul_index
    have h2 := ψ.ker.card_mul_index
    rw [Subgroup.index_ker] at h2
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    have e : Nat.card ψ.range * ψ.range.index = Nat.card ψ.range * Nat.card ψ.ker := by
      rw [h1, ← h2, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos e
  intro a
  have hd : ψ.range.index ∣ N := by rw [hidx, hker]; exact hcard
  obtain ⟨m, hm⟩ := hd
  have hmem : a ^ N ∈ ψ.range := by
    rw [hm, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.pow_index_mem _ a) m
  have := hrange hmem
  rw [MonoidHom.mem_ker, map_pow] at this
  exact this

end G
end PadicSections

end
