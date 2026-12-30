import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem towersResA_main {k L E : Type} [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E]
    [IsAlgClosed k] (W : ValuationSubring E)
    (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W)
    (hres : ∀ x : L, W.valuation (algebraMap L E x) ≤ 1 →
      ∃ c : k, W.valuation (algebraMap L E x - algebraMap L E (algebraMap k L c)) < 1)
    (a : E) (ha : IsAlgebraic L a) (haW : a ∈ W) :
    ∃ c : k, W.valuation (a - algebraMap L E (algebraMap k L c)) < 1 := by
  classical
  obtain ⟨p, hp0, hpa⟩ := ha
  have hne : p.support.Nonempty := Polynomial.nonempty_support_iff.2 hp0
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image p.support
    (fun i => W.valuation (algebraMap L E (p.coeff i))) hne
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  set q : L[X] := p * C (p.coeff j)⁻¹ with hq
  have hqc : ∀ i, q.coeff i = p.coeff i * (p.coeff j)⁻¹ := fun i => by
    rw [hq, Polynomial.coeff_mul_C]
  have hvj : W.valuation (algebraMap L E (p.coeff j)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hcj)
  have hqle : ∀ i, W.valuation (algebraMap L E (q.coeff i)) ≤ 1 := by
    intro i
    rw [hqc, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ p.support
    · rw [mul_inv_le_iff₀ (zero_lt_iff.2 hvj), one_mul]; exact hjmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi]; simp
  have hqj : q.coeff j = 1 := by rw [hqc, mul_inv_cancel₀ hcj]
  have hqa : aeval a q = 0 := by rw [hq, map_mul, hpa, zero_mul]
  set qE : E[X] := q.map (algebraMap L E) with hqE
  have hlift : qE ∈ Polynomial.lifts W.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨qE.coeff n, ?_⟩, rfl⟩
    rw [hqE, Polynomial.coeff_map]
    exact (W.valuation_le_one_iff _).1 (hqle n)
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.1 hlift
  have hQc : ∀ n, ((Q.coeff n : W) : E) = algebraMap L E (q.coeff n) := fun n => by
    have := congrArg (fun P => P.coeff n) hQ
    rw [hqE, Polynomial.coeff_map, Polynomial.coeff_map] at this
    exact this
  let ρ := IsLocalRing.residue W
  let ι : k →+* W := RingHom.codRestrict ((algebraMap L E).comp (algebraMap k L)) W hk
  let φ : k →+* IsLocalRing.ResidueField W := ρ.comp ι
  have hmax : ∀ x y : W, W.valuation ((x : E) - (y : E)) < 1 → ρ x = ρ y := by
    intro x y h
    apply (Ideal.Quotient.eq).2
    rw [ValuationSubring.valuation_lt_one_iff]
    simpa using h
  have hlift2 : Q.map ρ ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    have h1 : W.valuation (algebraMap L E (q.coeff n)) ≤ 1 := hqle n
    obtain ⟨c, hc⟩ := hres _ h1
    refine ⟨c, (hmax _ _ ?_).symm⟩
    rw [hQc]; exact hc
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.1 hlift2
  have hQj : Q.coeff j = 1 := Subtype.ext (by rw [hQc, hqj, map_one]; rfl)
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := congrArg (fun P => P.coeff j) hP
    simp [Polynomial.coeff_map, hQj] at this
  let a' : W := ⟨a, haW⟩
  have hroot : (P.map φ).IsRoot (ρ a') := by
    rw [hP, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom]
    have h0 : Q.eval a' = 0 := by
      apply W.subtype_injective
      have h5 : W.subtype (Q.eval a') = (Q.map W.subtype).eval a := by
        rw [Polynomial.eval_map, ← Polynomial.eval₂_at_apply]; rfl
      rw [h5, hQ, hqE, Polynomial.eval_map_algebraMap, hqa, map_zero]
    rw [h0, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP0 hroot
  refine ⟨c, ?_⟩
  have h2 : ρ (a' - ι c) = 0 := by rw [map_sub, ← hc]; simp [φ]
  have h3 := (Ideal.Quotient.eq_zero_iff_mem).1 h2
  rw [ValuationSubring.valuation_lt_one_iff] at h3
  simpa [a', ι] using h3

end G
end PadicSections

end
