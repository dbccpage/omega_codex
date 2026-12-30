import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.PoleBound
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem valuation_lt_one_of_rh_eq_zero (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) (x : IntegralClosureSubalgebra.I b u)
    (hx : rh M hM1 hu i x = 0) : (M.V i).valuation x.1 < 1 := by
  have hxV := itV M hM1 hu x.2 i
  have h0 : M.R i ⟨x.1, hxV⟩ = 0 := by rw [← IntegralClosureSubalgebra.red_of hxV]; exact hx
  have := (M.rd i).2.1
  have hnu : ¬ IsUnit (⟨x.1, hxV⟩ : M.V i) := fun hu' => by
    have := hu'.map (M.R i); rw [h0] at this; exact not_isUnit_zero this
  exact ((M.V i).valuation_lt_one_iff ⟨x.1, hxV⟩).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
theorem part_fac (hM1 : M1) (w : M.SpecialFibrePlace) {a : F} (ha : a ≠ 0) (i : Fin M.n) :
    ∃ g : IntegralClosureSubalgebra.I b (M.ch w), specialFibrePointHom M hM1 w g ≠ 0 ∧
      ((∀ w', M.SameChartValues w w' → w'.1 ≠ i) → (M.V i).valuation (g.1 * a) ≤ 1) := by
  by_cases hb : ∀ w', M.SameChartValues w w' → w'.1 ≠ i
  · obtain ⟨x, hx0, hx1⟩ := bad_eps M hM1 w i hb
    have hxne : x.1 ≠ 0 := fun h => by
      have : x = 0 := Subtype.ext h
      rw [this, map_zero] at hx1; exact hx1 rfl
    obtain ⟨K, hK⟩ := arch M hM1 i (valuation_lt_one_of_rh_eq_zero M hM1 (chart_eq_parameter_or_inv M w) i x hx0) hxne ha
    refine ⟨x ^ K, by rw [map_pow]; exact pow_ne_zero _ hx1, fun _ => ?_⟩
    have : (x ^ K).1 = x.1 ^ K := rfl
    rw [this]; exact hK
  · exact ⟨1, by rw [map_one]; exact one_ne_zero, fun h => absurd h hb⟩
theorem pole_fac (hM1 : M1) (w : M.SpecialFibrePlace) {a : F} (ha : a ≠ 0) (H1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1) (P : HPlace Ω F) :
    ∃ g : IntegralClosureSubalgebra.I b (M.ch w), specialFibrePointHom M hM1 w g ≠ 0 ∧
      ((M.ch w ∈ P.1 ∧ a ∉ P.1) → P.1.valuation (g.1 * a) ≤ 1) := by
  have := b.ok.1.1
  by_cases hb : M.ch w ∈ P.1 ∧ a ∉ P.1
  · obtain ⟨f, hf0, hf1⟩ := pole_f M hM1 w H1 P hb.1 hb.2
    obtain ⟨K, hK⟩ := pole_K P M.ff.1 hf0 ha
    refine ⟨f ^ K, by rw [map_pow]; exact pow_ne_zero _ hf1, fun _ => ?_⟩
    have : (f ^ K).1 = f.1 ^ K := rfl
    rw [this]; exact hK
  · exact ⟨1, by rw [map_one]; exact one_ne_zero, fun h => absurd h hb⟩
theorem ex_e (hM1 : M1) (w : M.SpecialFibrePlace) {a : F} (ha : a ≠ 0) (H1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1)
    (H2 : ∀ w', M.SameChartValues w w' → a ∈ M.V w'.1) :
    ∃ e : IntegralClosureSubalgebra.I b (M.ch w), specialFibrePointHom M hM1 w e ≠ 0 ∧ e.1 * a ∈ IntegralOverChart b (M.ch w) := by
  have := b.ok.1.1
  choose g1 hg1 hg1' using part_fac M hM1 w ha
  choose g2 hg2 hg2' using pole_fac M hM1 w ha H1
  set T := (finite_valuation_ne_one₂ M.ff.1 ha).toFinset
  set e := (∏ i, g1 i) * ∏ P ∈ T, g2 P
  have hM := hM1 l Ω κ F b M (M.ch w) (chart_eq_parameter_or_inv M w)
  have hAP : ∀ (x : IntegralClosureSubalgebra.I b (M.ch w)) (P : HPlace Ω F), M.ch w ∈ P.1 → x.1 ∈ P.1 :=
    fun x P hP => ((hM.1 x.1).1 x.2).2 P hP
  refine ⟨e, ?_, ?_⟩
  · rw [map_mul, map_prod, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => hg1 i)) (Finset.prod_ne_zero_iff.2 (fun P _ => hg2 P))
  refine (hM.1 _).2 ⟨fun i => ?_, fun P hP => ?_⟩
  · by_cases hb : ∀ w', M.SameChartValues w w' → w'.1 ≠ i
    · set rest : IntegralClosureSubalgebra.I b (M.ch w) := (∏ j ∈ Finset.univ.erase i, g1 j) * ∏ P ∈ T, g2 P
      have he : e = g1 i * rest := by
        rw [← mul_assoc, Finset.mul_prod_erase Finset.univ g1 (Finset.mem_univ i)]
      have h1 : e.1 * a = ((g1 i).1 * a) * rest.1 := by rw [he]; show (g1 i).1 * rest.1 * a = _; ring
      rw [h1]
      exact mul_mem (((M.V i).valuation_le_one_iff _).1 (hg1' i hb)) (itV M hM1 (chart_eq_parameter_or_inv M w) rest.2 i)
    · push Not at hb
      obtain ⟨w', hw', rfl⟩ := hb
      exact mul_mem (itV M hM1 (chart_eq_parameter_or_inv M w) e.2 _) (H2 w' hw')
  · by_cases haP : a ∈ P.1
    · exact mul_mem (hAP e P hP) haP
    · have hPT : P ∈ T := by
        rw [Set.Finite.mem_toFinset]
        intro h1; exact haP ((P.1.valuation_le_one_iff a).1 (le_of_eq h1))
      set rest : IntegralClosureSubalgebra.I b (M.ch w) := (∏ i, g1 i) * ∏ Q ∈ T.erase P, g2 Q
      have he : e = g2 P * rest := by
        show (∏ i, g1 i) * ∏ P ∈ T, g2 P = g2 P * ((∏ i, g1 i) * ∏ Q ∈ T.erase P, g2 Q)
        rw [← Finset.mul_prod_erase T g2 hPT]; ring
      have h1 : e.1 * a = ((g2 P).1 * a) * rest.1 := by rw [he]; show (g2 P).1 * rest.1 * a = _; ring
      rw [h1]
      exact mul_mem ((P.1.valuation_le_one_iff _).1 (hg2' P ⟨hP, haP⟩)) (hAP rest P hP)
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
