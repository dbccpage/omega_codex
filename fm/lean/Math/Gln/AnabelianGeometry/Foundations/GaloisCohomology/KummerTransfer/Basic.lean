import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.ProfiniteIdempotent

namespace PadicSections
namespace G
namespace ProRElementsKeptPlaces

theorem mem_of_isProRElement_of_card_quotient_lt {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    (N : Subgroup X) [N.Normal] (hN : IsOpen (N : Set X)) {r : ℕ} (hr : r.Prime)
    (hc : Nat.card (X ⧸ N) < r) (y : X) (hy : IsProRElement r y) : y ∈ N := by
  have := Subgroup.quotient_finite_of_isOpen N hN
  obtain ⟨k, hk⟩ := hy N ⟨hN, inferInstance⟩
  have h1 : (QuotientGroup.mk y : X ⧸ N) ^ (r ^ k) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 (orderOf_dvd_of_pow_eq_one h1)
  have hd : orderOf (QuotientGroup.mk y : X ⧸ N) ∣ Nat.card (X ⧸ N) := orderOf_dvd_natCard _
  have hpos : 0 < Nat.card (X ⧸ N) := Nat.card_pos
  have hle := Nat.le_of_dvd hpos hd
  rw [hj] at hle
  have hj0 : j = 0 := by
    by_contra h0
    have : r ≤ r ^ j := Nat.le_self_pow h0 r
    omega
  rw [hj0, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at hj
  exact hj

theorem isProRElement_conj₂ {X : Type} [Group X] [TopologicalSpace X] {r : ℕ} (y g : X) (hy : IsProRElement r y) :
    IsProRElement r (g * y * g⁻¹) := by
  intro M hM
  obtain ⟨k, hk⟩ := hy M hM
  refine ⟨k, ?_⟩
  rw [conj_pow]
  exact hM.2.conj_mem _ hk g

variable {E : Type} [Field E]

theorem act_one (W : ValuationSubring (HE.Cl E)) : HE.act (1 : HE.GK E) W = W := by
  ext a
  exact Iff.rfl

theorem keeps_conj {y : HE.GK E} {W : ValuationSubring (HE.Cl E)} (h : HE.CKeeps y W)
    (g : HE.GK E) : HE.CKeeps (g * y * g⁻¹) (HE.act g W) := by
  intro a
  show g.symm ((g * y * g⁻¹) a) ∈ W ↔ g.symm a ∈ W
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  exact h (g.symm a)

theorem keeps_pow {y : HE.GK E} {W : ValuationSubring (HE.Cl E)} (h : HE.CKeeps y W) (k : ℕ) :
    HE.CKeeps (y ^ k) W := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [pow_succ, AlgEquiv.mul_apply, ih, h]

end ProRElementsKeptPlaces
end G
end PadicSections
