import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm

namespace PadicSections
namespace G

open AbsoluteGrothendieck.ClassGroupPTorsion

theorem ncard_effective_mul_eq_card_classes {X : Type} (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ)
    (hQ : 2 ≤ Q) (hpr : ∀ E ∈ Pr, dg E = 0) (hfin : Finite (InvariantDegreeZeroClasses τ Pr)) (hc : Cnt τ Pr Q g)
    (n : ℕ) (hn : 2 * g ≤ n + 1) (D0 : X →₀ ℤ) (hD0 : Inv τ D0) (hd0 : dg D0 = n) :
    ((Eff τ n).ncard : ℤ) * ((Q : ℤ) - 1) = (Nat.card (InvariantDegreeZeroClasses τ Pr) : ℤ) * ((Q : ℤ) ^ (n + 1 - g) - 1) := by
  classical
  set S : (X →₀ ℤ) → Set (X →₀ ℤ) := fun F0 => {E | 0 ≤ E ∧ Inv τ E ∧ E - F0 ∈ Pr} with hS
  have hm : 1 ≤ n + 1 - g := by omega
  have hQ1 : (1 : ℤ) ≤ (Q : ℤ) ^ (n + 1 - g) - 1 := by
    have : (2 : ℤ) ≤ (Q : ℤ) ^ (n + 1 - g) := by
      calc (2 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
        _ = (Q : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (Q : ℤ) ^ (n + 1 - g) := pow_le_pow_right₀ (by omega) hm
    omega
  have hcS : ∀ F0 : X →₀ ℤ, Inv τ F0 → dg F0 = n →
      ((S F0).ncard : ℤ) * ((Q : ℤ) - 1) = (Q : ℤ) ^ (n + 1 - g) - 1 := by
    intro F0 hF hd
    have h := hc F0 hF (by rw [hd]; omega)
    have e : (dg F0 + 1 - g).toNat = n + 1 - g := by rw [hd]; omega
    rw [e] at h
    exact h
  set N := (S D0).ncard with hN
  have hSN : ∀ F0 : X →₀ ℤ, Inv τ F0 → dg F0 = n → (S F0).ncard = N := by
    intro F0 hF hd
    have h1 := hcS F0 hF hd
    have h2 := hcS D0 hD0 hd0
    have hq : ((Q : ℤ) - 1) ≠ 0 := by omega
    have := mul_right_cancel₀ hq (h1.trans h2.symm)
    exact_mod_cast this
  have hSfin : ∀ F0 : X →₀ ℤ, Inv τ F0 → dg F0 = n → (S F0).Finite := by
    intro F0 hF hd
    apply Set.finite_of_ncard_ne_zero
    intro h0
    have h1 := hcS F0 hF hd
    rw [h0] at h1
    simp at h1
    omega
  have hIz : ∀ E ∈ Eff τ n, E - D0 ∈ InvariantDegreeZeroDivisors τ := by
    intro E hE
    refine ⟨fun x => ?_, ?_⟩
    · rw [Finsupp.sub_apply, Finsupp.sub_apply, hE.2.1 x, hD0 x]
    · rw [zetaNorm_degree_sub, hE.2.2, hd0, sub_self]
  let ρ : Eff τ n → InvariantDegreeZeroClasses τ Pr := fun E =>
    ⟨QuotientAddGroup.mk' Pr (E.1 - D0), AddSubgroup.mem_map_of_mem _ (hIz E.1 E.2)⟩
  have hrep : ∀ c : InvariantDegreeZeroClasses τ Pr, ∃ d ∈ InvariantDegreeZeroDivisors τ, QuotientAddGroup.mk' Pr d = c.1 := by
    intro c
    obtain ⟨d, hd, e⟩ := AddSubgroup.mem_map.1 c.2
    exact ⟨d, hd, e⟩
  choose d hd hdc using hrep
  have exists_place_above₆ : ∀ c : InvariantDegreeZeroClasses τ Pr, {E : Eff τ n // ρ E = c} ≃ S (D0 + d c) := by
    intro c
    refine
      { toFun := fun E => ⟨E.1.1, E.1.2.1, E.1.2.2.1, ?_⟩
        invFun := fun E => ⟨⟨E.1, E.2.1, E.2.2.1, ?_⟩, ?_⟩
        left_inv := fun E => rfl
        right_inv := fun E => rfl }
    · have h := congrArg Subtype.val E.2
      change QuotientAddGroup.mk' Pr (E.1.1 - D0) = c.1 at h
      rw [← hdc c, QuotientAddGroup.mk'_eq_mk'] at h
      obtain ⟨z, hz, hz'⟩ := h
      have : E.1.1 - (D0 + d c) = -z := by rw [← hz']; abel
      rw [this]; exact Pr.neg_mem hz
    · have h1 := E.2.2.2
      have h2 := hpr _ h1
      rw [zetaNorm_degree_sub, zetaNorm_degree_add, hd0, (hd c).2] at h2
      change dg E.1 = n
      omega
    · apply Subtype.ext
      change QuotientAddGroup.mk' Pr (E.1 - D0) = c.1
      rw [← hdc c, QuotientAddGroup.mk'_eq_mk']
      refine ⟨-(E.1 - (D0 + d c)), Pr.neg_mem E.2.2.2, ?_⟩
      abel
  have hinvd : ∀ c : InvariantDegreeZeroClasses τ Pr, Inv τ (D0 + d c) ∧ dg (D0 + d c) = n := by
    intro c
    refine ⟨fun x => ?_, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.add_apply, hD0 x, (hd c).1 x]
    · rw [zetaNorm_degree_add, hd0, (hd c).2, add_zero]
  have hcardf : ∀ c : InvariantDegreeZeroClasses τ Pr, Nat.card {E : Eff τ n // ρ E = c} = N := by
    intro c
    rw [Nat.card_congr (exists_place_above₆ c), Nat.card_coe_set_eq]
    exact hSN _ (hinvd c).1 (hinvd c).2
  have hfinf : ∀ c : InvariantDegreeZeroClasses τ Pr, Finite {E : Eff τ n // ρ E = c} := by
    intro c
    have := (hSfin _ (hinvd c).1 (hinvd c).2).to_subtype
    exact Finite.of_equiv _ (exists_place_above₆ c).symm
  have : Fintype (InvariantDegreeZeroClasses τ Pr) := Fintype.ofFinite _
  have hE : Nat.card (Eff τ n) = Nat.card (InvariantDegreeZeroClasses τ Pr) * N := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv ρ), Nat.card_sigma]
    simp only [hcardf, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card]
  rw [← Nat.card_coe_set_eq, hE, Nat.cast_mul, mul_assoc, ← hcS D0 hD0 hd0]

end G
end PadicSections
