import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Coefficients

noncomputable section

namespace PadicSections
namespace G

open HR
open Classical

theorem mem_of_weightZetaTerm_indicator_ne_zero {k X : Type} [Field k] (Z : Set X) (w : X → k) (E : X →₀ ℕ)
    (h : weightZetaTerm (Z.indicator w) E ≠ 0) : ∀ x ∈ E.support, x ∈ Z := by
  intro x hx; by_contra hz; exact weightZetaTerm_ne _ E h x hx (Set.indicator_of_notMem hz _)

theorem weightZetaTerm_indicator_of_support_subset {k X : Type} [Field k] (Z : Set X) (w : X → k) (E : X →₀ ℕ)
    (h : ∀ x ∈ E.support, x ∈ Z) : weightZetaTerm (Z.indicator w) E = weightZetaTerm w E := by
  unfold weightZetaTerm Finsupp.prod
  exact Finset.prod_congr rfl fun x hx => by
    show Z.indicator w x ^ E x = w x ^ E x
    rw [Set.indicator_of_mem (h x hx)]

theorem add_t {k X : Type} [Field k] (w : X → k) (E1 E2 : X →₀ ℕ) :
    weightZetaTerm w (E1 + E2) = weightZetaTerm w E1 * weightZetaTerm w E2 := by
  unfold weightZetaTerm
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem finsupp_filter_mem_add_filter_not_mem {X : Type} (Y : Set X) (E : X →₀ ℕ) :
    E.filter (· ∈ Y) + E.filter (· ∉ Y) = E := by
  ext x
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  split_ifs <;> simp_all

theorem finsupp_filter_add_of_support_subset {X : Type} (Y : Set X) (E1 E2 : X →₀ ℕ) (h1 : ∀ x ∈ E1.support, x ∈ Y)
    (h2 : ∀ x ∈ E2.support, x ∈ Yᶜ) : (E1 + E2).filter (· ∈ Y) = E1 ∧ (E1 + E2).filter (· ∉ Y) = E2 := by
  have z2 : ∀ x, x ∈ Y → E2 x = 0 := fun x hx => by
    by_contra h0; exact (h2 x (Finsupp.mem_support_iff.2 h0)) hx
  have z1 : ∀ x, x ∉ Y → E1 x = 0 := fun x hx => by
    by_contra h0; exact hx (h1 x (Finsupp.mem_support_iff.2 h0))
  constructor <;> ext x <;> by_cases hx : x ∈ Y <;> simp [hx, z1 x, z2 x]

theorem weightZeta_eq_mul_indicator_compl {k X : Type} [Field k] (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : X → k) (Y : Set X)
    (hst : ∀ x, ph x ∈ Y ↔ x ∈ Y) :
    weightedOrbitZeta ph w = weightedOrbitZeta ph (Y.indicator w) * weightedOrbitZeta ph (Yᶜ.indicator w) := by
  ext m
  obtain ⟨U, hU⟩ := exists_finset_support_invariant_subset ph hfin m
  set F : ℕ → Finset (X →₀ ℕ) := fun n =>
    (Finset.finsuppAntidiag U n).filter (fun E => ∀ x, E (ph x) = E x) with hF
  have hc : ∀ (v : X → k) n, n ≤ m → PowerSeries.coeff n (weightedOrbitZeta ph v) = ∑ E ∈ F n, weightZetaTerm v E :=
    fun v n hn => coeff_zetaW_eq_sum_finsuppAntidiag ph v n U (fun E h1 h2 _ => hU n hn E h1 h2)
  have hmemF : ∀ n E, E ∈ F n ↔ (U.sum E = n ∧ E.support ⊆ U) ∧ ∀ x, E (ph x) = E x := by
    intro n E; simp [hF, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  rw [PowerSeries.coeff_mul, hc w m le_rfl]
  have hR : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 (weightedOrbitZeta ph (Y.indicator w)) *
      PowerSeries.coeff p.2 (weightedOrbitZeta ph (Yᶜ.indicator w)) =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).sigma (fun p => F p.1 ×ˢ F p.2),
        weightZetaTerm (Y.indicator w) x.2.1 * weightZetaTerm (Yᶜ.indicator w) x.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [hc _ p.1 (by omega), hc _ p.2 (by omega), Finset.sum_mul_sum, Finset.sum_product]
  rw [hR]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.2.1 + x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, E1, E2⟩ hx _
    rw [Finset.mem_sigma, Finset.mem_product] at hx
    obtain ⟨hp, h1, h2⟩ := hx
    rw [hmemF] at h1 h2 ⊢
    refine ⟨⟨?_, ?_⟩, fun x => ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1.1.1, h2.1.1]
      exact Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    · exact Finsupp.support_add.trans (Finset.union_subset h1.1.2 h2.1.2)
    · simp only [Finsupp.add_apply, h1.2, h2.2]
  · rintro ⟨p, E1, E2⟩ hx hne ⟨p', E1', E2'⟩ hx' hne' heq
    simp only at heq
    have s1 := mem_of_weightZetaTerm_indicator_ne_zero Y w E1 (left_ne_zero_of_mul hne)
    have s2 := mem_of_weightZetaTerm_indicator_ne_zero Yᶜ w E2 (right_ne_zero_of_mul hne)
    have s1' := mem_of_weightZetaTerm_indicator_ne_zero Y w E1' (left_ne_zero_of_mul hne')
    have s2' := mem_of_weightZetaTerm_indicator_ne_zero Yᶜ w E2' (right_ne_zero_of_mul hne')
    have f1 := finsupp_filter_add_of_support_subset Y E1 E2 s1 s2
    have f2 := finsupp_filter_add_of_support_subset Y E1' E2' s1' s2'
    have e1 : E1 = E1' := by rw [← f1.1, ← f2.1, heq]
    have e2 : E2 = E2' := by rw [← f1.2, ← f2.2, heq]
    rw [Finset.mem_sigma, Finset.mem_product, hmemF, hmemF] at hx hx'
    have ep : p = p' := by
      ext
      · rw [← hx.2.1.1.1, ← hx'.2.1.1.1, e1]
      · rw [← hx.2.2.1.1, ← hx'.2.2.1.1, e2]
    subst e1 e2 ep
    rfl
  · intro E hE hne
    rw [hmemF] at hE
    obtain ⟨⟨hs, hsub⟩, hinv⟩ := hE
    have hsplit := finsupp_filter_mem_add_filter_not_mem Y E
    have hv1 : weightZetaTerm (Y.indicator w) (E.filter (· ∈ Y)) = weightZetaTerm w (E.filter (· ∈ Y)) :=
      weightZetaTerm_indicator_of_support_subset Y w _ (fun x hx => by
        rw [Finsupp.support_filter, Finset.mem_filter] at hx; exact hx.2)
    have hv2 : weightZetaTerm (Yᶜ.indicator w) (E.filter (· ∉ Y)) = weightZetaTerm w (E.filter (· ∉ Y)) :=
      weightZetaTerm_indicator_of_support_subset Yᶜ w _ (fun x hx => by
        rw [Finsupp.support_filter, Finset.mem_filter] at hx; exact hx.2)
    have hsum : U.sum (E.filter (· ∈ Y)) + U.sum (E.filter (· ∉ Y)) = m := by
      rw [← Finset.sum_add_distrib, ← hs]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finsupp.add_apply, hsplit]
    have hsupp : ∀ q : X → Prop, (E.filter q).support ⊆ U := fun q =>
      (Finset.filter_subset _ _).trans hsub
    refine ⟨⟨(U.sum (E.filter (· ∈ Y)), U.sum (E.filter (· ∉ Y))),
      E.filter (· ∈ Y), E.filter (· ∉ Y)⟩, ?_, ?_, hsplit⟩
    · rw [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, hmemF, hmemF]
      refine ⟨hsum, ⟨⟨rfl, hsupp _⟩, fun x => ?_⟩, ⟨⟨rfl, (Finset.filter_subset _ _).trans hsub⟩, fun x => ?_⟩⟩
      · simp only [Finsupp.filter_apply, hst, hinv]
      · simp only [Finsupp.filter_apply, hst, hinv]
    · simp only
      rw [hv1, hv2, ← add_t, hsplit]; exact hne
  · rintro ⟨p, E1, E2⟩ _ hne
    simp only
    rw [add_t, weightZetaTerm_indicator_of_support_subset Y w E1 (mem_of_weightZetaTerm_indicator_ne_zero Y w E1 (left_ne_zero_of_mul hne)),
      weightZetaTerm_indicator_of_support_subset Yᶜ w E2 (mem_of_weightZetaTerm_indicator_ne_zero Yᶜ w E2 (right_ne_zero_of_mul hne))]

end G
end PadicSections
