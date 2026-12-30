import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

omit [Fact p.Prime] in
theorem cst_left {R : Type} [CommRing R] (t : Fin n → R) (i k : Fin (n + 1)) : cst t i i k = 1 :=
  Finset.prod_eq_one fun j _ => if_neg (by omega)

omit [Fact p.Prime] in
theorem cst_right {R : Type} [CommRing R] (t : Fin n → R) (i k : Fin (n + 1)) : cst t i k k = 1 :=
  Finset.prod_eq_one fun j _ => if_neg (by omega)

theorem factor_mk_eq_zero {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) {r : 𝕃 O F n} (h : r ∈ conditionLocalIdeal O 𝔠) :
    Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) r) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]

theorem entry_cocycle_upper {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
    {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ)
    (ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0)
    (hdiag : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin (n + 1)), δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y j j)) = 0)
    (v : WildPrime F) (hup : up v.1 = true) {i k : Fin (n + 1)} (hik : i < k)
    (hlow : ∀ (g : Dec v.1) (m : Fin (n + 1)), i < m → m < k →
      δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i m)) = 0 ∧
      δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y m k)) = 0) (g h : Dec v.1) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
      Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i i)) *
          δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y i k)) +
        Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y k k)) *
          δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) := by
  have tri (x : Dec v.1) (a b : Fin (n + 1)) (hab : b < a) : ((uL O F n).c v x).y a b ∈ conditionLocalIdeal O 𝔠 :=
    eqn_mem (Cond.Eqn.tri v x a b (by simp [Out, hup, hab]))
  rw [ent_mul hcl hp hδ ht v g h i k, Fintype.sum_eq_add i k (ne_of_lt hik) fun m hm => ?_]
  · rw [cst_left, cst_right, map_one, map_one, hdiag v h k, hdiag v g i]; ring
  · rcases lt_trichotomy m i with h1 | h1 | h1
    · rw [factor_mk_eq_zero hcl (tri g i m h1), ent_mem hcl hδ (tri g i m h1)]; ring
    · exact absurd h1 hm.1
    rcases lt_trichotomy m k with h2 | h2 | h2
    · obtain ⟨a1, a2⟩ := hlow g m h1 h2
      obtain ⟨b1, b2⟩ := hlow h m h1 h2
      rw [a1, b2]; ring
    · exact absurd h2 hm.2
    · rw [factor_mk_eq_zero hcl (tri h m k h2), ent_mem hcl hδ (tri h m k h2)]; ring

theorem entry_cocycle_lower {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
    {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ)
    (ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0)
    (hdiag : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin (n + 1)), δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y j j)) = 0)
    (v : WildPrime F) (hup : up v.1 = false) {i k : Fin (n + 1)} (hik : k < i)
    (hlow : ∀ (g : Dec v.1) (m : Fin (n + 1)), k < m → m < i →
      δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i m)) = 0 ∧
      δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y m k)) = 0) (g h : Dec v.1) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
      Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i i)) *
          δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y i k)) +
        Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y k k)) *
          δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) := by
  have tri (x : Dec v.1) (a b : Fin (n + 1)) (hab : a < b) : ((uL O F n).c v x).y a b ∈ conditionLocalIdeal O 𝔠 :=
    eqn_mem (Cond.Eqn.tri v x a b (by simp [Out, hup, hab]))
  rw [ent_mul hcl hp hδ ht v g h i k, Fintype.sum_eq_add i k (ne_of_gt hik) fun m hm => ?_]
  · rw [cst_left, cst_right, map_one, map_one, hdiag v h k, hdiag v g i]; ring
  · rcases lt_trichotomy i m with h1 | h1 | h1
    · rw [factor_mk_eq_zero hcl (tri g i m h1), ent_mem hcl hδ (tri g i m h1)]; ring
    · exact absurd h1.symm hm.1
    rcases lt_trichotomy k m with h2 | h2 | h2
    · obtain ⟨a1, a2⟩ := hlow g m h2 h1
      obtain ⟨b1, b2⟩ := hlow h m h2 h1
      rw [a1, b2]; ring
    · exact absurd h2.symm hm.2
    · rw [factor_mk_eq_zero hcl (tri h m k h2), ent_mem hcl hδ (tri h m k h2)]; ring

end ArtinAllFieldsProofs.ErasingExistenceDerivation
