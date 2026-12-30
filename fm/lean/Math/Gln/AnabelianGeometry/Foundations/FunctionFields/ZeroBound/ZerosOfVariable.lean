import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.FiniteDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE]

omit [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE] in
theorem place_valuation_eq_one_of_sub_one_lt_one (V : HPlace E FE) {h : FE} (hh : V.1.valuation (h - 1) < 1) :
    V.1.valuation h = 1 := by
  have e : h = 1 + (h - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem polynomial_image_decomposition (q : E[X]) : PolynomialToFunField (FE := FE) q =
    algebraMap E FE (q.coeff 0) + algebraMap (RatFunc E) FE RatFunc.X * PolynomialToFunField q.divX := by
  conv_lhs => rw [← X_mul_divX_add q]
  rw [map_add, map_mul, polynomialToFunField_X, polynomialToFunField_C, add_comm]

end

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]

theorem sum_mul_deg_le_finrank_ratFunc (hApp : PlaceWeakApproximation) (hRes : ResidueBasisLifts) (hCnt : IndependentModIrreducibleCount)
    (hDisc : AllPlacesDiscrete E FE) (S : Finset (HPlace E FE)) (m : HPlace E FE → ℕ)
    (hm : ∀ V ∈ S, ∀ t : FE, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ V.1.valuation t ^ m V) :
    ∑ V ∈ S, m V * V.deg ≤ Module.finrank (RatFunc E) FE := by
  classical
  set xF := algebraMap (RatFunc E) FE RatFunc.X
  have hT : ∀ V : S, ∃ t : FE, IsUnif V.1 t := fun V => (hDisc V.1).imp fun t ht => ht.1
  choose tt htt using hT
  have hX1 : ∀ V : S, V.1.1.valuation xF ≤ 1 := fun V =>
    (hm V.1 V.2 _ (htt V)).trans (pow_le_one₀ zero_le (htt V).1.le)
  have hC : ∀ V : S, ∃ c : Fin V.1.deg → FE, (∀ l, c l ∈ V.1.1) ∧ ∀ g : Fin V.1.deg → E,
      V.1.1.valuation (∑ l, algebraMap E FE (g l) * c l) < 1 → g = 0 :=
    fun V => hRes E FE V.1 (one_le_place_deg₄ V.1 (hX1 V))
  choose cc hcV hcR using hC
  set N := ∑ W ∈ S, m W
  have hH : ∀ V : S, ∃ h : FE, V.1.1.valuation (h - 1) < 1 ∧ ∀ W ∈ S, W ≠ V.1 →
      ∀ i : Fin (m V.1) × Fin V.1.deg, ∀ t : FE, IsUnif W t →
        W.1.valuation (h * (tt V ^ (i.1 : ℕ) * cc V i.2)) ≤ W.1.valuation t ^ N :=
    fun V => hApp E FE hDisc S V.1 (Fin (m V.1) × Fin V.1.deg)
      (fun i => tt V ^ (i.1 : ℕ) * cc V i.2) N
  choose hh hh1 hh2 using hH
  let J := (V : S) × (Fin (m V.1) × Fin V.1.deg)
  let b : J → FE := fun j => hh j.1 * (tt j.1 ^ (j.2.1 : ℕ) * cc j.1 j.2.2)
  have hcard : Fintype.card J = ∑ V ∈ S, m V * V.deg := by
    simp only [J, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun V => m V * V.deg)
  rw [← hcard]
  refine hCnt E FE J X irreducible_X b fun q hq => ?_
  by_contra hne
  push Not at hne
  obtain ⟨⟨V, a', l'⟩, h'⟩ := hne
  set v := V.1.1.valuation with hvdef
  set t := tt V
  have ht := htt V
  have ht0 : v t ≠ 0 := Voc_unif_ne_zero V.1 ht
  have htpos : 0 < v t := zero_lt_iff.2 ht0
  have hvh : v (hh V) = 1 := place_valuation_eq_one_of_sub_one_lt_one V.1 (hh1 V)
  have hXm := hm V.1 V.2 t ht
  have hle1 : ∀ f : E[X], v (PolynomialToFunField f) ≤ 1 := valuation_polynomial_le_one V.1 (hX1 V)
  have hcle : ∀ l, v (cc V l) ≤ 1 := fun l => (V.1.1.valuation_le_one_iff _).2 (hcV V l)
  set A := Finset.univ.filter fun a : Fin (m V.1) => ∃ l, ¬ X ∣ q ⟨V, (a, l)⟩
  have hA : A.Nonempty := ⟨a', Finset.mem_filter.2 ⟨Finset.mem_univ _, l', h'⟩⟩
  set a₀ := A.min' hA
  have ha₀ : a₀ ∈ A := A.min'_mem hA
  have hsmall : ∀ a : Fin (m V.1), a < a₀ → ∀ l, X ∣ q ⟨V, (a, l)⟩ := by
    intro a ha l
    by_contra hn
    exact absurd (A.min'_le a (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hn⟩)) (not_le.2 ha)
  set g := v t ^ ((a₀ : ℕ) + 1)
  have hm1 : (a₀ : ℕ) + 1 ≤ m V.1 := a₀.2
  have hXg : v xF ≤ g := hXm.trans (pow_le_pow_of_le_one zero_le ht.1.le hm1)
  have hg1 : g < 1 := pow_lt_one₀ zero_le ht.1 (by omega)
  have hgg : g < v t ^ (a₀ : ℕ) := pow_lt_pow_right_of_lt_one₀ htpos ht.1 (Nat.lt_succ_self _)
  have hdivX : ∀ f : E[X], X ∣ f → v (PolynomialToFunField f) ≤ g := by
    intro f hf
    rw [polynomial_image_decomposition, X_dvd_iff.1 hf, map_zero, zero_add, map_mul]
    exact (mul_le_of_le_one_right' (hle1 _)).trans hXg
  have hK : ∀ a : Fin (m V.1), a ≠ a₀ →
      v (∑ l, PolynomialToFunField (q ⟨V, (a, l)⟩) * b ⟨V, (a, l)⟩) ≤ g := by
    intro a ha
    refine Valuation.map_sum_le _ fun l _ => ?_
    simp only [b, map_mul, map_pow, hvh, one_mul]
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · calc v (PolynomialToFunField (q ⟨V, (a, l)⟩)) * (v t ^ (a : ℕ) * v (cc V l))
          ≤ v (PolynomialToFunField (q ⟨V, (a, l)⟩)) :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le ht.1.le) (hcle l))
        _ ≤ g := hdivX _ (hsmall a hlt l)
    · calc v (PolynomialToFunField (q ⟨V, (a, l)⟩)) * (v t ^ (a : ℕ) * v (cc V l))
          ≤ v t ^ (a : ℕ) := mul_le_of_le_one_left' (hle1 _) |>.trans (mul_le_of_le_one_right' (hcle l))
        _ ≤ g := pow_le_pow_of_le_one zero_le ht.1.le (by omega)
  have hG : ∀ V' : S, V' ≠ V →
      v (∑ i, PolynomialToFunField (q ⟨V', i⟩) * b ⟨V', i⟩) ≤ g := by
    intro V' hV'
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' (hle1 _)).trans ?_
    refine (hh2 V' V.1 V.2 (fun h => hV' (Subtype.ext h.symm)) i t ht).trans ?_
    exact pow_le_pow_of_le_one zero_le ht.1.le
      (hm1.trans (Finset.single_le_sum (fun W _ => Nat.zero_le (m W)) V.2))
  have hterm : ∀ l, PolynomialToFunField (q ⟨V, (a₀, l)⟩) * b ⟨V, (a₀, l)⟩ =
      hh V * t ^ (a₀ : ℕ) * (algebraMap E FE ((q ⟨V, (a₀, l)⟩).coeff 0) * cc V l) +
        hh V * t ^ (a₀ : ℕ) * (xF * (PolynomialToFunField (q ⟨V, (a₀, l)⟩).divX * cc V l)) := fun l => by
    rw [polynomial_image_decomposition (q ⟨V, (a₀, l)⟩)]
    simp only [b]
    ring
  set P := ∑ l, algebraMap E FE ((q ⟨V, (a₀, l)⟩).coeff 0) * cc V l
  set Q := ∑ l, PolynomialToFunField (q ⟨V, (a₀, l)⟩).divX * cc V l
  have hsum0 : ∑ l, PolynomialToFunField (q ⟨V, (a₀, l)⟩) * b ⟨V, (a₀, l)⟩ =
      hh V * t ^ (a₀ : ℕ) * P + hh V * t ^ (a₀ : ℕ) * (xF * Q) := by
    rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hP : v P = 1 := by
    apply le_antisymm
    · refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul]
      exact mul_le_one' ((V.1.1.valuation_le_one_iff _).2 (V.1.2.1 _)) (hcle l)
    · refine not_lt.1 fun hlt => ?_
      have h0 := hcR V _ hlt
      obtain ⟨l, hl⟩ := (Finset.mem_filter.1 ha₀).2
      apply hl
      rw [X_dvd_iff]
      exact congrFun h0 l
  have hQ : v (xF * Q) < 1 := by
    have hQ1 : v Q ≤ 1 := Valuation.map_sum_le _ fun l _ => by
      rw [map_mul]; exact mul_le_one' (hle1 _) (hcle l)
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_of_le_one_right' hQ1).trans hXg) hg1
  have hK0 : v (∑ l, PolynomialToFunField (q ⟨V, (a₀, l)⟩) * b ⟨V, (a₀, l)⟩) = v t ^ (a₀ : ℕ) := by
    have e1 : v (hh V * t ^ (a₀ : ℕ) * P) = v t ^ (a₀ : ℕ) := by
      rw [map_mul, map_mul, hvh, hP, one_mul, mul_one, map_pow]
    have e2 : v (hh V * t ^ (a₀ : ℕ) * (xF * Q)) = v t ^ (a₀ : ℕ) * v (xF * Q) := by
      rw [map_mul, map_mul, hvh, one_mul, map_pow]
    rw [hsum0, Valuation.map_add_eq_of_lt_left, e1]
    rw [e1, e2]
    exact mul_lt_of_lt_one_right (pow_pos htpos _) hQ
  have hsplit : ∑ j, PolynomialToFunField (q j) * b j =
      (∑ l, PolynomialToFunField (q ⟨V, (a₀, l)⟩) * b ⟨V, (a₀, l)⟩) +
        ((∑ a ∈ Finset.univ.erase a₀, ∑ l, PolynomialToFunField (q ⟨V, (a, l)⟩) * b ⟨V, (a, l)⟩) +
          ∑ V' ∈ Finset.univ.erase V, ∑ i, PolynomialToFunField (q ⟨V', i⟩) * b ⟨V', i⟩) := by
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ V), Fintype.sum_prod_type,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), add_assoc]
  have hR : v ((∑ a ∈ Finset.univ.erase a₀, ∑ l, PolynomialToFunField (q ⟨V, (a, l)⟩) * b ⟨V, (a, l)⟩) +
      ∑ V' ∈ Finset.univ.erase V, ∑ i, PolynomialToFunField (q ⟨V', i⟩) * b ⟨V', i⟩) ≤ g :=
    (Valuation.map_add _ _ _).trans (max_le
      (Valuation.map_sum_le _ fun a ha => hK a (Finset.ne_of_mem_erase ha))
      (Valuation.map_sum_le _ fun V' hV' => hG V' (Finset.ne_of_mem_erase hV')))
  have hv0 := congrArg v hq
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hR (hK0 ▸ hgg)), hK0,
    map_zero] at hv0
  exact pow_ne_zero _ ht0 hv0

end

end H
end PadicSections
