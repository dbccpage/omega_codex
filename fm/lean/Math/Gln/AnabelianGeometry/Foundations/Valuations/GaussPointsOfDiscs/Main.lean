import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.ExponentUnique
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.Conditional
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.AllDiscs
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussNormIndependence
open GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

omit [Fact l.Prime] in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem rel (hF : IsFunField Ω F) {f : F} (hf : Transcendental Ω f) (u : F) :
    ∃ (n : ℕ) (P : ℕ → Polynomial Ω), P n ≠ 0 ∧ ∑ k ∈ Finset.range (n + 1), aeval f (P k) * u ^ k = 0 := by
  obtain ⟨x0, hx0, halg0⟩ := hF.2.1
  haveI : Algebra.IsAlgebraic Ω⟮f⟯ F := isAlgebraic_adjoin_of_transcendental₅ x0 hx0 halg0 f hf
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Ω {f}) F := Algebra.IsAlgebraic.trans (Algebra.adjoin Ω {f}) Ω⟮f⟯ F
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Ω {f}) u
  have hco : ∀ k, ∃ P : Polynomial Ω, aeval f P = (p.coeff k : F) := by
    intro k
    have h : ((p.coeff k : Algebra.adjoin Ω {f}) : F) ∈ (aeval f : Polynomial Ω →ₐ[Ω] F).range :=
      (Algebra.adjoin_singleton_eq_range_aeval Ω f).le (p.coeff k).2
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hco
  refine ⟨p.natDegree, P, ?_, ?_⟩
  · intro h0
    have h := hP p.natDegree
    rw [h0, map_zero] at h
    exact (leadingCoeff_ne_zero.2 hp0) (Subtype.ext h.symm)
  · rw [aeval_eq_sum_range] at hpu
    rw [← hpu]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP, Algebra.smul_def]; rfl

end GaussNormIndependence

theorem LtL_M5_AP_holds : PlaceLiesOverDiscGaussPoint := by
  intro l _ Ω κ F _ _ _ _ b f u V hF hf hu
  have hΩ := LtL_algClosed b
  obtain ⟨n, P, hPn, hrel⟩ := GaussNormIndependence.rel hF hf u
  have hc : ∀ k, aeval f (P k) ≠ 0 → P k ≠ 0 := fun k h h0 => h (by rw [h0, map_zero])
  have hcn : aeval f (P n) ≠ 0 := by
    intro h0; apply hPn
    exact (transcendental_iff_injective.1 hf) (by rw [map_zero]; exact h0)
  have hfac : ∀ k, aeval f (P k) = algebraMap Ω F (P k).leadingCoeff *
      ((P k).roots.map fun a => f - algebraMap Ω F a).prod := by
    intro k
    conv_lhs => rw [(IsAlgClosed.splits (P k)).eq_prod_roots]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp
  have hne0 : ∀ x : Ω, f - algebraMap Ω F x ≠ 0 := by
    intro x h0
    rw [sub_eq_zero] at h0
    exact hf (h0 ▸ isAlgebraic_algebraMap x)
  by_cases hex : ∃ a₀ : Ω, ∀ a : Ω, V.valuation (f - algebraMap Ω F a₀) ≤ V.valuation (f - algebraMap Ω F a)
  · obtain ⟨a₀, ha₀⟩ := hex
    by_cases hr : ∃ r : Ω, V.valuation (f - algebraMap Ω F a₀) = V.valuation (algebraMap Ω F r)
    · obtain ⟨r, hr⟩ := hr
      have hr0 : r ≠ 0 := by
        rintro rfl; rw [map_zero, map_zero] at hr; exact hne0 a₀ ((Valuation.zero_iff _).1 hr)
      have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr0
      have hvR : V.valuation (algebraMap Ω F r) ≠ 0 := (Valuation.ne_zero_iff _).2 hR
      refine ⟨a₀, r, hr0, hu.1, fun c' hc' => ?_⟩
      have e : (f - algebraMap Ω F a₀) / algebraMap Ω F r - algebraMap Ω F c' =
          (f - algebraMap Ω F (a₀ + r * c')) / algebraMap Ω F r := by
        rw [map_add, map_mul]; field_simp; ring
      rw [e, map_div₀]
      apply le_antisymm
      · rw [div_le_one₀ (zero_lt_iff.2 hvR)]
        have e2 : f - algebraMap Ω F (a₀ + r * c') =
            (f - algebraMap Ω F a₀) - algebraMap Ω F r * algebraMap Ω F c' := by rw [map_add, map_mul]; ring
        rw [e2]
        refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq hr) ?_)
        rw [map_mul]; exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ((hu.1 c').2 hc'))
      · rw [le_div_iff₀ (zero_lt_iff.2 hvR), one_mul, ← hr]; exact ha₀ _
    · push_neg at hr
      exfalso
      have hrep : ∀ k, ∃ (lam : Ω) (m : ℕ) (w : F), aeval f (P k) ≠ 0 →
          (aeval f (P k) = algebraMap Ω F lam * (f - algebraMap Ω F a₀) ^ m * w ∧ V.valuation (w - 1) < 1 ∧ lam ≠ 0) := by
        intro k
        obtain ⟨lam, m, w, hl, hw, hp⟩ := GaussNormIndependence.exists_prod_sub_eq_const_mul_pow_mul_unit hr (P k).roots
        refine ⟨(P k).leadingCoeff * lam, m, w, fun hck => ⟨?_, hw, mul_ne_zero (leadingCoeff_ne_zero.2 (hc k hck)) hl⟩⟩
        rw [hfac k, hp, map_mul]; ring
      choose lam m w hrep using hrep
      exact GaussNormIndependence.contra hu (hne0 a₀) n (fun k => aeval f (P k)) hrel hcn lam m w hrep
        (fun k k' hk hk' h => GaussNormIndependence.indep hr (hrep k hk).2.2 (hrep k' hk').2.2 hΩ h)
  · push_neg at hex
    exfalso
    have hrep : ∀ k, ∃ (lam : Ω) (m : ℕ) (w : F), m = 0 ∧ (aeval f (P k) ≠ 0 →
        (aeval f (P k) = algebraMap Ω F lam * (1 : F) ^ m * w ∧ V.valuation (w - 1) < 1 ∧ lam ≠ 0)) := by
      intro k
      obtain ⟨lam, w, hl, hw, hp⟩ := GaussNormIndependence.exists_prod_sub_eq_const_mul_principal_unit hex (P k).roots
      refine ⟨(P k).leadingCoeff * lam, 0, w, rfl, fun hck => ⟨?_, hw, mul_ne_zero (leadingCoeff_ne_zero.2 (hc k hck)) hl⟩⟩
      rw [hfac k, hp, map_mul, pow_zero, mul_one]; ring
    choose lam m w hm0 hrep using hrep
    exact GaussNormIndependence.contra hu one_ne_zero n (fun k => aeval f (P k)) hrel hcn lam m w hrep
      (fun k k' _ _ _ => by rw [hm0 k, hm0 k'])

theorem gaussPointsOfDiscs_holds : M5 := gaussPointsOfDiscs_of_disc_of_addingDisc LtL_M5_AP_holds existsFunctionAddingDisc_holds

end PadicSections.G.LocalCurveModels
