import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.Count
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction

namespace PadicSections
namespace G

theorem transferRankLe_holds (l : ℕ) : TransferRankLe l := by
  intro G _ _ _ _ _ hl hP N hN hNo g hg hc rN rH hDN hDH
  obtain ⟨b, hb⟩ := hP N hN hNo
  have hk : ∀ x : G, x ^ (l ^ b) ∈ N := by
    intro x
    have := Subgroup.pow_index_mem N x
    rwa [hb] at this
  have hl0 : 0 < l := hl.pos
  have hl1 : 1 < l := hl.one_lt
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, Subgroup.index_eq_one] at hb
    exact hg (hb ▸ Subgroup.mem_top g)
  have main : ∀ c, b ≤ c → c * rN ≤ c * rH + b * rN := by
    intro c hbc
    have hc1 : 1 ≤ c := le_trans hb1 hbc
    have hA := hDN c hc1
    have hB := hDH c hc1
    have hC := hDN b hb1
    unfold HasCharacterRankAtPower at hA hB hC
    have fA : Finite {ψ : N →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((ψ.ker : Subgroup N) : Set N)} :=
      Nat.finite_of_card_ne_zero (by rw [hA]; exact (pow_pos hl0 _).ne')
    have fB : Finite {f : (N ⊔ Subgroup.zpowers g : Subgroup G) →*
        Multiplicative (ZMod (l ^ c)) //
        IsOpen ((f.ker : Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) :
          Set (N ⊔ Subgroup.zpowers g : Subgroup G))} :=
      Nat.finite_of_card_ne_zero (by rw [hB]; exact (pow_pos hl0 _).ne')
    have fC : Finite {χ : N →* Multiplicative (ZMod (l ^ b)) //
        IsOpen ((χ.ker : Subgroup N) : Set N)} :=
      Nat.finite_of_card_ne_zero (by rw [hC]; exact (pow_pos hl0 _).ne')
    have h := card_characters_le_sup_zpowers l hl0 N hN hNo g hc b c hbc hk
    rw [hA, hB, hC, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hl1).1 h
  by_contra hlt
  push Not at hlt
  have h := main (b * rN + b + 1) (by omega)
  have h2 : (b * rN + b + 1) * (rH + 1) ≤ (b * rN + b + 1) * rN := Nat.mul_le_mul_left _ hlt
  rw [mul_add, mul_one] at h2
  linarith

end G
end PadicSections
