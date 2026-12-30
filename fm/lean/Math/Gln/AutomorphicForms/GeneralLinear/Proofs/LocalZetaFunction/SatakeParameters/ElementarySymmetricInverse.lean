import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.HeckeEigenvalues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementarySymmetricInverse
open GeneralLinearForms.LocalZetaFunction

theorem esymm0 (s : Multiset ℂ) : s.esymm 0 = 1 := by simp [Multiset.esymm]

theorem esymmCons (a : ℂ) (s : Multiset ℂ) (j : ℕ) : (a ::ₘ s).esymm (j + 1) = a * s.esymm j + s.esymm (j + 1) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map, add_comm]
  congr 1
  simp only [Function.comp, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

theorem esymmBig (s : Multiset ℂ) (j : ℕ) (h : s.card < j) : s.esymm j = 0 := by
  unfold Multiset.esymm; rw [Multiset.powersetCard_eq_empty j h]; simp

theorem esymmTop (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  unfold Multiset.esymm; rw [Multiset.powersetCard_self]; simp

theorem esymmInv (β : Multiset ℂ) (h0 : (0 : ℂ) ∉ β) : ∀ j ≤ β.card, (β.map (·⁻¹)).esymm j * β.prod = β.esymm (β.card - j) := by
  induction β using Multiset.induction with
  | empty => intro j hj; simp at hj; subst hj; simp [esymm0]
  | cons a s ih =>
    have ha : a ≠ 0 := fun h => h0 (h ▸ Multiset.mem_cons_self a s)
    have hs : (0 : ℂ) ∉ s := fun h => h0 (Multiset.mem_cons_of_mem h)
    have ih' := ih hs
    intro j hj
    rw [Multiset.card_cons] at hj ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    cases j with
    | zero =>
      rw [esymm0, one_mul, Nat.sub_zero, ← Multiset.card_cons a s, esymmTop, Multiset.prod_cons]
    | succ j' =>
      rw [esymmCons]
      have e1 : s.card + 1 - (j' + 1) = s.card - j' := by omega
      rw [e1]
      have hj' : j' ≤ s.card := by omega
      have i1 := ih' j' hj'
      by_cases hlt : j' = s.card
      · rw [hlt, Nat.sub_self, esymm0, esymmBig (s.map (·⁻¹)) (s.card + 1) (by rw [Multiset.card_map]; omega)]
        rw [hlt, Nat.sub_self, esymm0] at i1
        have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
        linear_combination i1 + ((s.map (·⁻¹)).esymm s.card * s.prod) * hinv
      · have i2 := ih' (j' + 1) (by omega)
        obtain ⟨t, ht⟩ : ∃ t, s.card - j' = t + 1 := ⟨s.card - j' - 1, by omega⟩
        have ht' : s.card - (j' + 1) = t := by omega
        rw [ht, esymmCons]
        rw [ht] at i1
        rw [ht'] at i2
        have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
        linear_combination i1 + a * i2 + ((s.map (·⁻¹)).esymm j' * s.prod) * hinv

theorem main : DualInvertsSatakeParameters := by
  intro m β F hβ h0 hF
  have hp : β.prod ≠ 0 := Multiset.prod_ne_zero h0
  have hTop : β.esymm m = β.prod := by rw [← hβ]; exact esymmTop β
  have key : ∀ j ≤ m, (β.map (·⁻¹)).esymm j = β.esymm (m - j) * (β.esymm m)⁻¹ := by
    intro j hj
    have := esymmInv β h0 j (by rw [hβ]; exact hj)
    rw [hβ] at this
    rw [hTop, ← this]; field_simp
  have h1 : dl m F = MvPolynomial.bind₁ (fun j => if j = m + 1 then MvPolynomial.X m else MvPolynomial.X (m - j) * MvPolynomial.X (m + 1)) F := rfl
  rw [h1]
  show MvPolynomial.eval₂Hom (RingHom.id ℂ) (ev1 m β) _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) (ev1 m (β.map (·⁻¹))) F
  rw [MvPolynomial.eval₂Hom_bind₁]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun j hj _ => ?_) rfl
  have hjm := hF j hj
  by_cases hj1 : j = m + 1
  · subst hj1
    simp only [if_true, MvPolynomial.eval₂Hom_X', ev1]
    rw [if_neg (by omega), key m le_rfl, Nat.sub_self, esymm0, one_mul, inv_inv]
  · simp only [if_neg hj1, map_mul, MvPolynomial.eval₂Hom_X', ev1, if_true]
    rw [if_neg (by omega), key j (by omega)]

end GeneralLinearForms.Proofs₂.ElementarySymmetricInverse
