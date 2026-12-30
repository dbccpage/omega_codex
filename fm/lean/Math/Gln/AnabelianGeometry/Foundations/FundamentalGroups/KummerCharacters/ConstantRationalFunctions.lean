import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace ConstantRationalFunctions

open Polynomial IsDedekindDomain WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero RatFuncLinearPrimes

variable {k : Type} [Field k] [IsAlgClosed k]

theorem eq_C_of_forall_not_X_sub_C_dvd (p : k[X]) (h : ∀ b : k, ¬ (X - C b ∣ p)) : ∃ γ : k, p = C γ := by
  by_cases hd : p.natDegree = 0
  · exact ⟨p.coeff 0, eq_C_of_natDegree_eq_zero hd⟩
  · exfalso
    have hdeg : p.degree ≠ 0 := by
      intro h0
      apply hd
      exact natDegree_eq_of_degree_eq_some h0
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root p hdeg
    exact h b (dvd_iff_isRoot.2 hb)

omit [IsAlgClosed k] in
theorem mem_pointPrime_iff_X_sub_C_dvd (b : k) (p : k[X]) : p ∈ (ue b).asIdeal ↔ X - C b ∣ p := Ideal.mem_span_singleton

omit [IsAlgClosed k] in
theorem not_both (g : RatFunc k) (b : k) (h1 : X - C b ∣ g.num) (h2 : X - C b ∣ g.denom) : False := by
  have hu := (RatFunc.isCoprime_num_denom g).isUnit_of_dvd' h1 h2
  have := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_sub_C] at this
  exact one_ne_zero this

theorem const (g : RatFunc k) (h : ∀ b : k, wv (some (ue b)) g = 1) :
    ∃ γ : k, g = algebraMap k (RatFunc k) γ := by
  have hg := RatFunc.num_div_denom g
  have hn : ∀ b : k, ¬ (X - C b ∣ g.num) := by
    intro b hb
    have hnd : ¬ (X - C b ∣ g.denom) := fun h2 => not_both g b hb h2
    have h1 : wv (some (ue b)) (algebraMap k[X] (RatFunc k) g.num) < 1 :=
      (wv_some_polynomial_lt_one_iff _ _).2 ((mem_pointPrime_iff_X_sub_C_dvd b _).2 hb)
    have h2 : wv (some (ue b)) (algebraMap k[X] (RatFunc k) g.denom) = 1 :=
      wv_some_polynomial_eq_one_of_notMem _ (fun hm => hnd ((mem_pointPrime_iff_X_sub_C_dvd b _).1 hm))
    have := h b
    rw [← hg, map_div₀, h2, div_one] at this
    exact absurd this (ne_of_lt h1)
  have hd : ∀ b : k, ¬ (X - C b ∣ g.denom) := by
    intro b hb
    have hnn : ¬ (X - C b ∣ g.num) := fun h2 => not_both g b h2 hb
    have h1 : wv (some (ue b)) (algebraMap k[X] (RatFunc k) g.denom) < 1 :=
      (wv_some_polynomial_lt_one_iff _ _).2 ((mem_pointPrime_iff_X_sub_C_dvd b _).2 hb)
    have h2 : wv (some (ue b)) (algebraMap k[X] (RatFunc k) g.num) = 1 :=
      wv_some_polynomial_eq_one_of_notMem _ (fun hm => hnn ((mem_pointPrime_iff_X_sub_C_dvd b _).1 hm))
    have := h b
    rw [← hg, map_div₀, h2] at this
    rw [one_div, inv_eq_one] at this
    exact absurd this (ne_of_lt h1)
  obtain ⟨α, hα⟩ := eq_C_of_forall_not_X_sub_C_dvd _ hn
  obtain ⟨β, hβ⟩ := eq_C_of_forall_not_X_sub_C_dvd _ hd
  refine ⟨α / β, ?_⟩
  rw [← hg, hα, hβ, map_div₀, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

end ConstantRationalFunctions
end G
end PadicSections
