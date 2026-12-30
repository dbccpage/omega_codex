import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.GaussRingExtension
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Incomparability
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem valuation_multiset_sum_lt_one {L : Type} [Field L] (W : ValuationSubring L) (s : Multiset L)
    (h : ∀ y ∈ s, W.valuation y < 1) : W.valuation s.sum < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (h a (Multiset.mem_cons_self _ _))
        (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)))

theorem valuation_multiset_prod_lt_one {L : Type} [Field L] (W : ValuationSubring L) (t : Multiset L)
    (h : ∀ z ∈ t, W.valuation z < 1) (ht : t ≠ 0) : W.valuation t.prod < 1 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero ht
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.prod_cons, map_mul]
  have h1 := h a (Multiset.mem_cons_self _ _)
  have h2 : W.valuation t'.prod ≤ 1 := (W.valuation_le_one_iff _).2
    (multiset_prod_mem _ (fun z hz => (W.valuation_le_one_iff _).1
      (h z (Multiset.mem_cons_of_mem hz)).le))
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1

theorem valuation_esymm_lt_one {L : Type} [Field L] (W : ValuationSubring L) (s : Multiset L)
    (hs : ∀ z ∈ s, W.valuation z < 1) (j : ℕ) (hj : 0 < j) : W.valuation (s.esymm j) < 1 := by
  unfold Multiset.esymm
  apply valuation_multiset_sum_lt_one
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  rw [Multiset.mem_powersetCard] at ht
  refine valuation_multiset_prod_lt_one W t (fun z hz => hs z (Multiset.mem_of_le ht.1 hz)) ?_
  intro h0; rw [h0, Multiset.card_zero] at ht; omega

theorem vieta_valuation_coeff_lt_one_of_roots_lt_one {L : Type} [Field L] [IsAlgClosed L] (W : ValuationSubring L)
    (p : Polynomial L) (hp : p.Monic) (hr : ∀ z, p.eval z = 0 → W.valuation z < 1) :
    ∀ k < p.natDegree, W.valuation (p.coeff k) < 1 := by
  intro k hk
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rw [coeff_eq_esymm_roots_of_card hcard hk.le, hp.leadingCoeff, one_mul, map_mul, map_pow,
    Valuation.map_neg, map_one, one_pow, one_mul]
  exact valuation_esymm_lt_one W _ (fun z hz => hr z ((mem_roots hp.ne_zero).1 hz)) _ (by omega)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem norm_coeff_lt_one_of_valuation_aeval_lt_one (i : Fin M.n) (q : Polynomial Ω)
    (h : (M.V i).valuation (aeval M.t q) < 1) : ∀ μ, ‖b.j (q.coeff μ)‖ < 1 := by
  by_cases hq : q = 0
  · intro μ; simp [hq]
  obtain ⟨c, hc, q', hq', rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq
  rw [map_mul, aeval_C, map_mul, ← polynomialEvalValuationRing_coe M i, polynomialEvalValuationRing_unit M i hq', mul_one] at h
  have hc1 := (valuation_algebraMap_lt_one_iff_norm M i c).1 h
  intro μ
  rw [coeff_C_mul, map_mul, norm_mul, coeff_map]
  have : ‖b.j (b.O.subtype (q'.coeff μ))‖ ≤ 1 := (b.ok.2.2.1 _).1 (q'.coeff μ).2
  calc ‖b.j c‖ * ‖b.j (b.O.subtype (q'.coeff μ))‖ ≤ ‖b.j c‖ * 1 :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hc1

theorem valuation_algebraMap_lt_one_iff_gauss (i : Fin M.n) (W : ValuationSubring (AlgebraicClosure Ω⟮M.t⟯))
    (hW : ∀ a : Ω⟮M.t⟯, algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯) a ∈ W ↔ (a : F) ∈ M.V i)
    (a : Ω⟮M.t⟯) :
    W.valuation (algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯) a) < 1 ↔
      (M.V i).valuation (a : F) < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  rw [valuation_lt_one_iff_inv_notMem₇ W ((_root_.map_ne_zero _).2 ha), valuation_lt_one_iff_inv_notMem₇ (M.V i) ha', ← map_inv₀, hW,
    IntermediateField.coe_inv]

end
end PadicSections.G.LocalCurveModels
