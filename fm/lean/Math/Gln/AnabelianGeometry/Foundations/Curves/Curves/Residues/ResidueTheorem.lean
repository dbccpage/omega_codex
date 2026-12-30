import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FormsResiduesStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.RegularOnLine
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.RegularForms

namespace PadicSections
namespace V

open B Polynomial

theorem residueSumOfTraceLemmas_holds : ResidueSumOfTraceLemmas := by
  classical
  intro hB hE hD hX hL hTR k F _ _ _ _ hF r hr ω
  obtain ⟨-, hUnif, hDiv, -, -, -, hrank⟩ := hB k F hF
  obtain ⟨y, hy0, -⟩ := hX k F hF ∅ 0
  have hspan : ∀ z : F, O.dd (k := k) z ≠ 0 → ∀ w : KaehlerDifferential k F,
      ∃ c : F, c • O.dd (k := k) z = w :=
    fun z hz => (finrank_eq_one_iff_of_nonzero' _ hz).1 hrank
  obtain ⟨g, rfl⟩ := hspan y hy0 ω
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hyne : y ≠ 0 := fun e => hy0 (by rw [e]; simp [O.dd])
  obtain ⟨Dg, hDg⟩ := hDiv g hg0
  obtain ⟨Dy, hDy⟩ := hDiv y hyne
  set S : Finset (HPlace k F) := Dg.support ∪ Dy.support with hS
  set m : ℕ := 1 + ∑ V ∈ S, ((Dg V).natAbs + (Dy V).natAbs) with hm
  obtain ⟨x, hx0, hxS⟩ := hX k F hF S m
  obtain ⟨h, hh⟩ := hspan x hx0 (g • O.dd (k := k) y)
  have hxne : x ≠ 0 := fun e => hx0 (by rw [e]; simp [O.dd])
  have hmS : ∀ V ∈ S, (Dg V).natAbs + (Dy V).natAbs + 1 ≤ m := by
    intro V hV
    have := Finset.single_le_sum (f := fun V => (Dg V).natAbs + (Dy V).natAbs)
      (fun _ _ => Nat.zero_le _) hV
    omega
  have hxlt : ∀ V ∈ S, V.1.valuation x < 1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hUnif V
    refine lt_of_le_of_lt (hxS V hV t ht) ?_
    exact pow_lt_one₀ zero_le ht.1 (by omega)
  have hoff : ∀ V, V ∉ S → V.1.valuation g ≤ 1 ∧ V.1.valuation y ≤ 1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hUnif V
    have h1 : Dg V = 0 := by
      by_contra hc; exact hV (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hc))
    have h2 : Dy V = 0 := by
      by_contra hc; exact hV (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hc))
    rw [hDg V t ht, hDy V t ht, h1, h2, zpow_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hreg : ∀ V, V ∉ S → ∀ t, IsUnif V t → ∃ w : F,
      g • O.dd (k := k) y = w • O.dd (k := k) t ∧ V.1.valuation w ≤ 1 := by
    intro V hV t ht
    obtain ⟨u, hu, hvu⟩ := differential_regular_of_regular hE hD hF V t ht y (hoff V hV).2
    refine ⟨g * u, by rw [hu, mul_smul], ?_⟩
    rw [map_mul]; exact mul_le_one' (hoff V hV).1 hvu
  have hres0 : ∀ V, V ∉ S → r V (g • O.dd (k := k) y) = 0 := fun V hV =>
    residue_eq_zero_of_regular₂ V (r V) (hr V) g y (hoff V hV).1 (hoff V hV).2
  have hreg0 : ∀ (V : HPlace k F) (t : F), IsUnif V t → V.1.valuation x < 1 →
      ∃ u : F, (x * h) • O.dd (k := k) x = u • O.dd (k := k) t ∧ V.1.valuation u ≤ 1 := by
    intro V t ht hvx
    rw [mul_smul, hh]
    by_cases hV : V ∈ S
    · have hnn : ∀ D : HDiv k F, 0 ≤ ((D V).natAbs : ℤ) + D V := fun D => by omega
      have hz : ∀ (D : HDiv k F) (f : F), IsDivOf k F f D →
          V.1.valuation (t ^ (D V).natAbs * f) ≤ 1 := by
        intro D f hf
        rw [map_mul, map_pow, hf V t ht, ← zpow_natCast, ← zpow_add₀ (Voc_unif_ne_zero V ht),
          ← Int.toNat_of_nonneg (hnn D), zpow_natCast]
        exact pow_le_one₀ zero_le ht.1.le
      have hx' : V.1.valuation x ≤ V.1.valuation t ^ ((Dg V).natAbs + (Dy V).natAbs + 1) :=
        (hxS V hV t ht).trans (pow_le_pow_right_of_le_one' ht.1.le (hmS V hV))
      exact exists_smul_differential_of_high_order_zero hE hD hF V t ht x g y _ _ (hz Dg g hDg) (hz Dy y hDy) hx'
    · obtain ⟨w, hw, hvw⟩ := hreg V hV t ht
      refine ⟨x * w, by rw [hw, mul_smul], ?_⟩
      rw [map_mul]; exact mul_le_one' hvx.le hvw
  set T := TraceToAdjoin (k := k) x h with hTdef
  have hxmem : x ∈ IntermediateField.adjoin k {x} := IntermediateField.mem_adjoin_simple_self k x
  have hpoly : ∃ P : k[X], x * T = aeval x P := by
    apply exists_eq_aeval_of_regular_on_line
    intro a
    by_cases ha : a = 0
    · subst ha
      obtain ⟨p, q, hq, he⟩ := hL k F hF x (x * h) hx0 hreg0
      refine ⟨p, q, hq, ?_⟩
      rw [← he, trace_mul_of_mem_adjoin x x h hxmem]
    · have hdxa : O.dd (k := k) (x - algebraMap k F a) = O.dd (k := k) x := by simp [O.dd]
      have hyp : ∀ (V : HPlace k F) (t : F), IsUnif V t →
          V.1.valuation (x - algebraMap k F a) < 1 → ∃ u : F,
            h • O.dd (k := k) (x - algebraMap k F a) = u • O.dd (k := k) t ∧
              V.1.valuation u ≤ 1 := by
        intro V t ht hva
        rw [hdxa, hh]
        apply hreg V _ t ht
        intro hV
        have h1 := hxlt V hV
        have hlt : V.1.valuation (algebraMap k F a) < 1 := by
          have e : algebraMap k F a = x - (x - algebraMap k F a) := by ring
          rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hva)
        have hu : V.1.valuation (algebraMap k F a) * V.1.valuation (algebraMap k F a⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
        have h2 : V.1.valuation (algebraMap k F a⁻¹) ≤ 1 :=
          (V.1.valuation_le_one_iff _).2 (V.2.1 _)
        have h3 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
        rw [hu] at h3
        exact lt_irrefl _ h3
      obtain ⟨p, q, hq, he⟩ := hL k F hF (x - algebraMap k F a) h (by rw [hdxa]; exact hx0) hyp
      rw [trace_eq_of_adjoin_eq _ x h (adjoin_sub_algebraMap_eq x a)] at he
      refine ⟨X * p.comp (X - C a), q.comp (X - C a), by simp [eval_comp, hq], ?_⟩
      simp only [map_mul, aeval_comp, aeval_X, map_sub, aeval_C]
      rw [← he]; ring
  obtain ⟨P, hP⟩ := hpoly
  have hxi0 : O.dd (k := k) x⁻¹ = (-(x⁻¹ ^ 2)) • O.dd (k := k) x := by
    simp only [O.dd, Derivation.leibniz_inv, neg_smul]
  have hdxi : O.dd (k := k) x⁻¹ ≠ 0 := by
    rw [hxi0]; exact smul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (inv_ne_zero hxne))) hx0
  have hform : (-(x ^ 2) * h) • O.dd (k := k) x⁻¹ = g • O.dd (k := k) y := by
    rw [hxi0, ← mul_smul, ← hh]
    congr 1
    field_simp
  have hypi : ∀ (V : HPlace k F) (t : F), IsUnif V t → V.1.valuation x⁻¹ < 1 →
      ∃ u : F, (-(x ^ 2) * h) • O.dd (k := k) x⁻¹ = u • O.dd (k := k) t ∧
        V.1.valuation u ≤ 1 := by
    intro V t ht hv
    rw [hform]
    apply hreg V _ t ht
    intro hV
    have h1 := hxlt V hV
    have h3 := lt_of_le_of_lt (mul_le_of_le_one_right' hv.le) h1
    rw [← map_mul, mul_inv_cancel₀ hxne, map_one] at h3
    exact lt_irrefl _ h3
  obtain ⟨p, q, hq, he⟩ := hL k F hF x⁻¹ (-(x ^ 2) * h) hdxi hypi
  rw [trace_eq_of_adjoin_eq _ x _ (adjoin_singleton_inv_eq₃ x),
    trace_mul_of_mem_adjoin x _ h (neg_mem (pow_mem hxmem 2))] at he
  have he' : aeval x⁻¹ q * (-(x * aeval x P)) = aeval x⁻¹ p := by
    rw [← he, ← hP]; ring
  have hP0 := polynomial_eq_zero_of_regular_at_infinity x hxne (aeval_injective_of_differential_ne_zero hF _ hdxi) P p q hq he'
  have hT0 : T = 0 := by
    rw [hP0, map_zero] at hP
    exact (mul_eq_zero.1 hP).resolve_left hxne
  obtain ⟨hfin, hsum⟩ := hTR k F hF x h hx0 hreg0 r hr 0 1 (by simp)
    (by rw [← hTdef, hT0]; simp)
  rw [hh] at hsum
  have hsub : {V | r V (g • O.dd (k := k) y) ≠ 0} ⊆ {V : HPlace k F | V.1.valuation x < 1} := by
    intro V hV
    by_contra hc
    exact hV (hres0 V (fun hS' => hc (hxlt V hS')))
  refine ⟨hfin.subset hsub, ?_⟩
  have hcongr : ∀ V : HPlace k F, r V (g • O.dd (k := k) y) =
      ∑ᶠ (_ : V.1.valuation x < 1), r V (g • O.dd (k := k) y) := by
    intro V
    rw [finsum_eq_if]
    split_ifs with hc
    · rfl
    · by_contra hne
      exact hc (hsub hne)
  rw [finsum_congr hcongr]
  simpa using hsum

theorem residue_sum_of_trace_lemmas_algebraic_finite : ResidueSumOfTraceToLine := by
  intro hB hE hD hX hL hTR k F _ _ _ _ _ hF
  exact residueSumOfTraceLemmas_holds hB hE hD hX hL hTR k F hF

end V
end PadicSections
