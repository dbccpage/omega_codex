import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.TwoPointFunction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem coeff_eq_zero_of_partial_sum_eq_coeff {K L : Type} [Field K] [Field L] [Algebra K L] (E : HDiv K L) (P : HPlace K L → Prop)
    {Q : HPlace K L} (hQ : P Q) (hnn : ∀ R, P R → R ≠ Q → 0 ≤ E R)
    (hsum : (E.sum fun R n => if P R then n else 0) = E Q) : ∀ R, P R → R ≠ Q → E R = 0 := by
  have e1 : (E.sum fun R n => if P R then n else 0) =
      ((E + Finsupp.single Q (-E Q)).sum fun R n => if P R then n else 0) + E Q := by
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun R a b => by split_ifs <;> simp),
      Finsupp.sum_single_index (by simp), if_pos hQ]
    ring
  have h0 : ((E + Finsupp.single Q (-E Q)).sum fun R n => if P R then n else 0) = 0 := by omega
  intro R hR hRQ
  have := coeff_eq_zero_of_partial_sum_eq_zero (E + Finsupp.single Q (-E Q)) P (fun R' hR' => by
    by_cases h : R' = Q
    · subst h; simp
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]; exact hnn R' hR' h) h0 R hR
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hRQ, add_zero] at this

theorem exists_function_one_add_simple_pole (h2 : M2) (hc : ModelConstantsStatement) (M : GaussModel b F) (T : Set M.SpecialFibrePlace) (hbad : ∀ v, ¬ M.Gd v → v ∈ T)
    (Q : HPlace Ω F) (w : M.SpecialFibrePlace) (hw : M.Gd w) (hwT : w ∈ T) (hQ : M.PlaceReducesTo₂ Q w)
    (ph : F) (E : HDiv Ω F) (e : HDiv κ (M.Fb w.1)) (hDph : IsPrincipalDivisorOf ph E) (hDe : IsPrincipalDivisorOf (M.red w.1 ph) e)
    (hphV : ∀ j, ph ∈ M.V j) (hEQ : E Q = -1) (polarization_condition : ∀ R, R ≠ Q → E R < 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T)
    (hew : e w.2 = -1) (jumpPattern_of_ne : ∀ j, j ≠ w.1 → M.red j ph = 0)
    (hT0 : ∀ v ∈ T, v ≠ w → v.1 = w.1 → Val v.2 (M.red v.1 ph) 0) :
    ∃ (Ef : HDiv Ω F) (e' : ∀ j, HDiv κ (M.Fb j)), Ef ∈ Prin Ω F ∧ Ef Q = -1 ∧
      (∀ R, R ≠ Q → Ef R ≠ 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T) ∧
      (∀ v, M.Gd v → (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = e' v.1 v.2) ∧
      (∀ j, j ≠ w.1 → e' j = 0) ∧ (∀ v ∈ T, v ≠ w → e' v.1 v.2 = 0) ∧ e' w.1 w.2 = -1 ∧
      ((e' w.1).sum fun _ n => n) = 0 := by
  have hΩ : IsAlgClosed Ω := LtL_algClosed b
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  have hunif : ∀ R : HPlace Ω F, ∃ t, IsUnif R t := fun R => PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 R
  have hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv Ω F, IsDivOf Ω F f D := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.1
  have hreg : ∀ R, R ≠ Q → ∀ v ∈ T, M.PlaceReducesTo₂ R v → ph ∈ R.1 := by
    intro R hRQ v hv hRv
    obtain ⟨t, ht⟩ := hunif R
    refine (DivisorOrderValuation.mem_place_iff_ord_nonneg hDph.2 R t ht).2 ?_
    by_contra hlt; push Not at hlt
    exact polarization_condition R hRQ hlt v hRv hv
  obtain ⟨tQ, htQ⟩ := hunif Q
  have hvph : Q.1.valuation ph = Q.1.valuation tQ ^ (-1 : ℤ) := by rw [hDph.2 Q tQ htQ, hEQ]
  have norms_le_uniformBound : 1 < Q.1.valuation ph := by
    rw [hvph, zpow_neg_one]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ htQ), htQ.1⟩
  set f : F := 1 + ph with hfdef
  have hfV : ∀ j, f ∈ M.V j := fun j => add_mem (M.V j).one_mem (hphV j)
  have hred : ∀ j, M.red j f = 1 + M.red j ph := fun j => by
    rw [hfdef, gaussModel_red_add₃ M j (M.V j).one_mem (hphV j), gaussModel_red_one₃]
  obtain ⟨s, hs⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex (M.rd w.1).1 w.2
  have hvr : w.2.1.valuation (M.red w.1 ph) = w.2.1.valuation s ^ (-1 : ℤ) := by rw [hDe.2 w.2 s hs, hew]
  have hbigr : 1 < w.2.1.valuation (M.red w.1 ph) := by
    rw [hvr, zpow_neg_one]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs), hs.1⟩
  have hvrf : w.2.1.valuation (M.red w.1 f) = w.2.1.valuation (M.red w.1 ph) := by
    rw [hred, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hbigr)]
  have hrf0 : M.red w.1 f ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvrf; rw [← hvrf] at hbigr; exact absurd hbigr (by simp)
  have hex : ∀ j, ∃ D : HDiv κ (M.Fb j), IsPrincipalDivisorOf (M.red j f) D ∧ (j ≠ w.1 → D = 0) := by
    intro j
    by_cases hj : j = w.1
    · subst hj
      obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base κ (M.Fb w.1) (M.rd w.1).1).2.2.1 _ hrf0
      exact ⟨D, ⟨hrf0, hD⟩, fun h => absurd rfl h⟩
    · refine ⟨0, ⟨?_, ?_⟩, fun _ => rfl⟩
      · rw [hred, jumpPattern_of_ne j hj, add_zero]; exact one_ne_zero
      · rw [hred, jumpPattern_of_ne j hj, add_zero]; exact fun V t _ => by simp
  choose e' he' he'0 using hex
  have hf0 : f ≠ 0 := by
    intro h
    apply hrf0
    rw [h]; unfold GaussModel.red; rw [dif_pos (M.V w.1).zero_mem]; exact map_zero _
  obtain ⟨Ef, hEf⟩ := hdiv f hf0
  have hEfQ : Ef Q = -1 := by
    have hvf : Q.1.valuation f = Q.1.valuation ph := by
      rw [hfdef, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact norms_le_uniformBound)]
    rw [← hEQ]
    exact order_eq_of_valuation_eq hEf hDph.2 htQ hvf
  have hew' : e' w.1 w.2 = -1 := by
    rw [← hew]; exact (order_eq_of_valuation_eq hDe.2 (he' w.1).2 hs hvrf.symm).symm
  have hT' : ∀ v ∈ T, v ≠ w → e' v.1 v.2 = 0 := by
    intro v hv hvw
    by_cases hj : v.1 = w.1
    · have hv1 := hT0 v hv hvw hj
      obtain ⟨sv, hsv⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex (M.rd v.1).1 v.2
      have hlt : v.2.1.valuation (M.red v.1 ph) < 1 := by
        have : v.2.1.valuation (M.red v.1 ph - algebraMap κ _ 0) < 1 := hv1
        simpa using this
      have hv1' : v.2.1.valuation (M.red v.1 f) = 1 := by
        rw [hred, add_comm, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
      exact (DivisorOrderValuation.valuation_eq_one_iff_ord_eq_zero (he' v.1).2 v.2 sv hsv).1 hv1'
    · rw [he'0 v.1 hj]; rfl
  have hcnv : ∀ v, (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) =
      ∑ j, (e' j).sum fun W m => if M.SameChartValues v ⟨j, W⟩ then m else 0 :=
    fun v => degree_over_place_eq_sum_reduction_orders hc M f Ef ⟨hf0, hEf⟩ e' he' v
  have hfR : ∀ R, R ≠ Q → ∀ v ∈ T, M.PlaceReducesTo₂ R v → 0 ≤ Ef R := by
    intro R hRQ v hv hRv
    obtain ⟨t, ht⟩ := hunif R
    exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hEf R t ht).1 (R.1.add_mem _ _ R.1.one_mem (hreg R hRQ v hv hRv))
  have hdeg : ((e' w.1).sum fun _ n => n) = 0 := by
    have h0 := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions κ (M.Fb w.1) (M.rd w.1).1 (e' w.1)
      ⟨_, hrf0, (he' w.1).2⟩
    have hd1 := (PadicSections.V.CBaseT_base κ (M.Fb w.1) (M.rd w.1).1).2.2.2.2.2.1
    unfold HDiv.deg at h0
    simpa [hd1] using h0
  refine ⟨Ef, e', ⟨f, hf0, hEf⟩, hEfQ, fun R hRQ hR v hRv hvT => ?_,
    fun v hv => degree_over_good_place_eq_order hc h2 M f Ef ⟨hf0, hEf⟩ e' he' v hv, he'0, hT', hew', hdeg⟩
  by_cases hvw : v = w
  · subst hvw
    have hs0 := degree_over_good_place_eq_order hc h2 M f Ef ⟨hf0, hEf⟩ e' he' v hw
    rw [hew', ← hEfQ] at hs0
    exact hR (coeff_eq_zero_of_partial_sum_eq_coeff Ef (fun R => M.PlaceReducesTo₂ R v) hQ (fun R' h1 h2' => hfR R' h2' v hvT h1) hs0 R hRv hRQ)
  ·
    have hs0 : (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = 0 := by
      rw [hcnv v]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun W _ => ?_
      split_ifs with hsm
      · have hxT : (⟨j, W⟩ : M.SpecialFibrePlace) ∈ T := by
          by_cases hgv : M.Gd v
          · rw [hgv.1 _ hsm]; exact hvT
          · exact hbad _ (not_good_of_placeEquiv_of_not_good h2 M hgv hsm)
        have hxw : (⟨j, W⟩ : M.SpecialFibrePlace) ≠ w := by
          intro h
          apply hvw
          have : M.SameChartValues w v := (h2 l Ω κ F b M).1.symm (h ▸ hsm)
          exact hw.1 v this
        exact hT' _ hxT hxw
      · rfl
    have hnn : ∀ R', M.PlaceReducesTo₂ R' v → 0 ≤ Ef R' := by
      intro R' hR'v
      have hR'Q : R' ≠ Q := by
        rintro rfl; exact hvw (eq_of_Ov_of_Gd h2 M hw hQ hR'v)
      exact hfR R' hR'Q v hvT hR'v
    exact hR (coeff_eq_zero_of_partial_sum_eq_zero Ef (fun R => M.PlaceReducesTo₂ R v) hnn hs0 R hRv)

end
end PadicSections.G.LocalCurveModels
