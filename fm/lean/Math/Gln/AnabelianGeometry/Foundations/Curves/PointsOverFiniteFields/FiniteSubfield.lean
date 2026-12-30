import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.KummerWords
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerCharBasics

theorem teichmuller_one₃ {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) : om.om 1 = 1 := by
  obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
  have h2 : om.om 1 = om.om 1 * om.om 1 := by rw [← om.mul, one_mul]
  have hne : om.om 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow] at h
    · exact zero_ne_one h
    · have : 2 ≤ p ^ n := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ ≤ p ^ n := Nat.le_self_pow (by omega) p
      omega
  have := mul_left_cancel₀ hne (h2.symm.trans (mul_one _).symm)
  exact this

theorem teichmuller_pow₂ {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (x : AlgebraicClosure k)
    (m : ℕ) : om.om (x ^ m) = om.om x ^ m := by
  induction m with
  | zero => simp [teichmuller_one₃]
  | succ m ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem norm_teichmuller {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (x : AlgebraicClosure k)
    (hx : x ≠ 0) : ‖om.om x‖ = 1 := by
  obtain ⟨n, hn, h⟩ := om.root x hx
  have h1 : ‖om.om x‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, h, norm_one]
  have hpos : p ^ n - 1 ≠ 0 := by
    have : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ ≤ p ^ n := Nat.le_self_pow (by omega) p
    omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos).1 h1

theorem mem_of_pow_card {L : Type} [Field L] (k0 : Subfield L) [Finite k0] (z : L)
    (hz : z ^ Nat.card k0 = z) : z ∈ k0 := by
  classical
  letI : Fintype k0 := Fintype.ofFinite k0
  by_contra hzk
  set P : Polynomial L := Polynomial.X ^ Nat.card k0 - Polynomial.X with hP
  have hq : 1 < Nat.card k0 := Finite.one_lt_card
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hdeg : P.natDegree = Nat.card k0 := FiniteField.X_pow_card_sub_X_natDegree_eq L hq
  let S : Finset L := insert z (Finset.univ.image (fun a : k0 => (a : L)))
  have hsub : S ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp only [Polynomial.IsRoot, hP, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.1 ha with h | h
    · rw [h, hz, sub_self]
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      have : b ^ Nat.card k0 = b := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card b
      rw [← SubmonoidClass.coe_pow, this, sub_self]
  have hcard : S.card = Nat.card k0 + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.coe_injective,
      Finset.card_univ, Nat.card_eq_fintype_card]
    intro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
    exact hzk (hb ▸ b.2)
  have h1 := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  omega

end TeichmullerCharBasics
end G
end PadicSections
