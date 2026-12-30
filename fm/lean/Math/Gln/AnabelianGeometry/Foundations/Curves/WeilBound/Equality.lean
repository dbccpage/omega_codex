import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G

private lemma norm_multiset_prod_le_pow_card₂ (c : ℝ) (hc : 0 ≤ c) :
    ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ c) → ‖s.prod‖ ≤ c ^ Multiset.card s := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha : ‖a‖ ≤ c := h a (Multiset.mem_cons_self a s)
    have hs : ‖s.prod‖ ≤ c ^ Multiset.card s :=
      ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    exact mul_le_mul ha hs (norm_nonneg _) hc

theorem norm_sq_eq_of_le_sqrt_of_norm_prod_eq (Q : ℝ) (hQ : 0 < Q) (zs : Multiset ℂ) (n : ℕ)
    (hcard : Multiset.card zs = 2 * n) (hle : ∀ z ∈ zs, ‖z‖ ≤ Real.sqrt Q)
    (hprod : ‖zs.prod‖ = Q ^ n) (z : ℂ) (hz : z ∈ zs) : ‖z‖ ^ 2 = Q := by
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hz
  set c := Real.sqrt Q with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr hQ
  have hcc : c * c = Q := Real.mul_self_sqrt hQ.le
  rw [Multiset.card_cons] at hcard
  have hrest : ‖rest.prod‖ ≤ c ^ Multiset.card rest :=
    norm_multiset_prod_le_pow_card₂ c hc.le rest (fun w hw => hle w (Multiset.mem_cons_of_mem hw))
  rw [Multiset.prod_cons, norm_mul] at hprod
  have hQn : Q ^ n = c * c ^ Multiset.card rest := by
    rw [← hcc, ← pow_two, ← pow_mul, ← pow_succ', hcard]
  have hz' : ‖z‖ ≤ c := hle z (Multiset.mem_cons_self z rest)
  have hpos : 0 < c ^ Multiset.card rest := pow_pos hc _
  have hge : c ≤ ‖z‖ := by
    by_contra hnot
    have hlt : ‖z‖ < c := lt_of_not_ge hnot
    have : ‖z‖ * ‖rest.prod‖ < c * c ^ Multiset.card rest := by
      calc ‖z‖ * ‖rest.prod‖ ≤ ‖z‖ * c ^ Multiset.card rest :=
            mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
        _ < c * c ^ Multiset.card rest := mul_lt_mul_of_pos_right hlt hpos
    linarith
  have heq : ‖z‖ = c := le_antisymm hz' hge
  rw [heq, pow_two, hcc]

theorem norm_sq_eq_of_norm_prod_eq : NormSqEqOfNormProdEq := by
  intro Q hQ zs n hcard hle hprod z hz
  exact norm_sq_eq_of_le_sqrt_of_norm_prod_eq Q hQ zs n hcard hle hprod z hz

end G
end PadicSections
