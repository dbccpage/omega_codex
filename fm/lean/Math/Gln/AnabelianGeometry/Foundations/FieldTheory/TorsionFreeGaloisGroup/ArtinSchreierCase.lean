import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.DedekindIndependence

namespace PadicSections
namespace G

open Finset Polynomial

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem fix_of_pow_char (p : ℕ) [Fact p.Prime] [CharP A p] (σ : A ≃ₐ[E] A) {z : A}
    (hz : z ^ p = z) : σ z = z := by
  have h1 : z ∈ (⊥ : Subfield A) := (Subfield.mem_bot_iff_pow_eq_self A p).2 hz
  obtain ⟨n, rfl⟩ := (mem_bot_iff_intCast p A).1 h1
  exact map_intCast σ n

theorem not_AS (p : ℕ) [hp : Fact p.Prime] [CharP A p] [IsAlgClosed A]
    (σ : A ≃ₐ[E] A) (hσ : orderOf σ = p) : False := by
  have hq : σ ^ p = 1 := hσ ▸ pow_orderOf_eq_one σ
  obtain ⟨w0, hw0⟩ : ∃ w0 : A, CyclicPowerTrace σ p w0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := dedekind_independence_pow_algEquiv hσ (fun _ => 1) (fun x => by simpa [CyclicPowerTrace] using hcon x) 0
      hp.out.pos
    exact one_ne_zero this
  set c := CyclicPowerTrace σ p w0 with hcdef
  have hc : σ c = c := cyclicPowerTrace_fix hq w0
  set U := ∑ j ∈ range p, (j : A) * (σ ^ j) w0 with hU
  have hsU : σ U + c = U := by
    have h1 : ∑ j ∈ range p, ((j + 1 : ℕ) : A) * (σ ^ (j + 1)) w0 = U :=
      sum_range_shift_of_eq (fun j => (j : A) * (σ ^ j) w0) p (by simp [CharP.cast_eq_zero])
    have h2 : ∑ j ∈ range p, (σ ^ (j + 1)) w0 = c :=
      sum_range_shift_of_eq (fun j => (σ ^ j) w0) p (by simp [hq])
    have h3 : σ U = ∑ j ∈ range p, (j : A) * (σ ^ (j + 1)) w0 := by
      rw [hU, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_natCast, ← algEquiv_pow_succ_apply]
    rw [h3]
    conv_rhs => rw [← h1]
    rw [← h2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  set y := -U / c with hy
  have hsy : σ y = y + 1 := by
    have e : σ U = U - c := by linear_combination hsU
    rw [hy, map_div₀, map_neg, hc, e]
    field_simp
    ring
  set a := y ^ p - y with ha
  have hsa : σ a = a := by
    rw [ha, map_sub, map_pow, hsy, add_pow_char, one_pow]
    ring
  set u := a / c * w0 with hu
  have hTu : CyclicPowerTrace σ p u = a := by
    rw [hu, cyclicPowerTrace_mul (by rw [map_div₀, hsa, hc]), ← hcdef]
    field_simp
  have hdeg : (X ^ p - X - C u : A[X]).degree = p := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    rw [degree_X_add_C]
    exact_mod_cast hp.out.one_lt
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (X ^ p - X - C u : A[X])
    (by rw [hdeg]; exact_mod_cast hp.out.ne_zero)
  have hβ' : β ^ p - β = u := by
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hβ
    exact sub_eq_zero.1 hβ
  set t := CyclicPowerTrace σ p β with ht
  have hst : σ t = t := cyclicPowerTrace_fix hq β
  have htp : t ^ p - t = a := by
    rw [← hTu, ← hβ', ht]
    unfold CyclicPowerTrace
    rw [sum_pow_char, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sub, map_pow]
  have hz : (y - t) ^ p = y - t := by
    rw [sub_pow_char]
    linear_combination ha - htp
  have hfix := fix_of_pow_char p σ hz
  rw [map_sub, hsy, hst] at hfix
  have : (1 : A) = 0 := by linear_combination hfix
  exact one_ne_zero this

end G
end PadicSections
