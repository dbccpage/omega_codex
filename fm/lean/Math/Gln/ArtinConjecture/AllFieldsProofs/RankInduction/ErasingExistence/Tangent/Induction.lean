import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Positions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

def hgt (q : WildPrime F × Fin (n + 1) × Fin (n + 1)) : ℕ := ((q.2.1 : ℕ) - q.2.2) + ((q.2.2 : ℕ) - q.2.1)

section
variable {𝔠 : Cond F} {Z : WildPrime F → Set ℕ} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
  {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ)
  (hoff : ∀ (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)), ¬ Across (Z v) i k →
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) = 0)
  (ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0)

include hδ hoff in
theorem inter_zero {q : WildPrime F × Fin (n + 1) × Fin (n + 1)} (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2)
    (IH : ∀ q' : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q'.1 q'.2.1 q'.2.2 → hgt q' < hgt q →
      ∀ g : Dec q'.1.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q'.1 g).y q'.2.1 q'.2.2)) = 0)
    (m : Fin (n + 1)) (hb : (q.2.1 < m ∧ m < q.2.2) ∨ (q.2.2 < m ∧ m < q.2.1)) (g : Dec q.1.1) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 g).y q.2.1 m)) = 0 ∧
      δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 g).y m q.2.2)) = 0 := by
  obtain ⟨v, i, k⟩ := q
  obtain ⟨hik, hA, hC, hO, hT⟩ := hq
  simp only at hik hA hC hO hT hb IH ⊢
  have one (a b : Fin (n + 1)) (hab : a ≠ b) (hout : ¬ Out (up v.1) a b) (hyp496 : v ∈ 𝔠.tie → a.1 ≤ n / 2 ∧ b.1 ≤ n / 2)
      (hh : hgt (v, a, b) < hgt (v, i, k)) : δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y a b)) = 0 := by
    by_cases A : Across (Z v) a b
    · by_cases C : Across (𝔠.cut v) a b
      · exact ent_mem hcl hδ (eqn_mem (Cond.Eqn.cut v g a b C))
      · exact IH (v, a, b) ⟨hab, A, C, hout, hyp496⟩ hh g
    · exact hoff v g a b A
  have outs : ∀ a b : Fin (n + 1), ((i < a ∧ a ≤ b ∧ b ≤ k) ∨ (k ≤ b ∧ b ≤ a ∧ a < i) ∨ (i ≤ a ∧ a ≤ b ∧ b < k) ∨
      (k < b ∧ b ≤ a ∧ a ≤ i)) → ¬ Out (up v.1) a b := by
    intro a b hab
    cases hu : up v.1 <;> simp only [Out, hu] at hO ⊢ <;> simp at hO ⊢ <;> omega
  have ne1 : i ≠ m := by rintro rfl; omega
  have ne2 : m ≠ k := by rintro rfl; omega
  refine ⟨one i m ne1 (outs i m (by omega)) (fun h => by have := hT h; omega) (by simp only [hgt]; omega),
    one m k ne2 (outs m k (by omega)) (fun h => by have := hT h; omega) (by simp only [hgt]; omega)⟩

include hp hδ hoff ht in
theorem law_at {q : WildPrime F × Fin (n + 1) × Fin (n + 1)} (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2)
    (IH : ∀ q' : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q'.1 q'.2.1 q'.2.2 → hgt q' < hgt q →
      ∀ g : Dec q'.1.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q'.1 g).y q'.2.1 q'.2.2)) = 0)
    (g h : Dec q.1.1) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 (g * h)).y q.2.1 q.2.2)) =
      chi hcl q.1 q.2.1 g * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 h).y q.2.1 q.2.2)) +
        chi hcl q.1 q.2.2 h * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 g).y q.2.1 q.2.2)) := by
  have hdiag : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin (n + 1)), δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y j j)) = 0 :=
    fun v g j => hoff v g j j (not_across_self (Z v) j)
  have iz := inter_zero hcl hδ hoff hq IH
  obtain ⟨v, i, k⟩ := q
  obtain ⟨hik, -, -, hO, -⟩ := hq
  simp only at hik hO iz ⊢
  cases hu : up v.1
  · have hki : k < i := by simp only [Out, hu] at hO; simp at hO; exact lt_of_le_of_ne hO (Ne.symm hik)
    exact entry_cocycle_lower hcl hp hδ ht hdiag v hu hki (fun g m h1 h2 => iz m (.inr ⟨h1, h2⟩) g) g h
  · have hik' : i < k := by simp only [Out, hu] at hO; simp at hO; exact lt_of_le_of_ne hO hik
    exact entry_cocycle_upper hcl hp hδ ht hdiag v hu hik' (fun g m h1 h2 => iz m (.inl ⟨h1, h2⟩) g) g h

include hp hδ hoff ht in
theorem vanish [IsCNL (𝕃 O F n ⧸ 𝔭)] (L : ∀ v : WildPrime F, LocBasis v.1) (N : ℕ)
    (hgen : ∀ q : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q.1 q.2.1 q.2.2 → hgt q < N →
      ∀ o, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 (gen (L q.1) o)).y q.2.1 q.2.2)) = 0) :
    ∀ q : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q.1 q.2.1 q.2.2 → hgt q < N →
      ∀ g : Dec q.1.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 g).y q.2.1 q.2.2)) = 0 := by
  intro q
  induction h : hgt q using Nat.strong_induction_on generalizing q with
  | _ M ih =>
  intro hq hN g
  have IH : ∀ q' : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q'.1 q'.2.1 q'.2.2 → hgt q' < hgt q →
      ∀ g : Dec q'.1.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q'.1 g).y q'.2.1 q'.2.2)) = 0 :=
    fun q' hq' hlt => ih (hgt q') (h ▸ hlt) q' rfl hq' (by omega)
  exact ent_zero_of_gens hcl hp q.1 (L q.1) hq.1 hδ (law_at hcl hp hδ hoff ht hq IH)
    (hgen q hq (by rw [h]; exact hN) none) (fun t => hgen q hq (by rw [h]; exact hN) (some t)) g

end

end ArtinAllFieldsProofs.ErasingExistenceDerivation
