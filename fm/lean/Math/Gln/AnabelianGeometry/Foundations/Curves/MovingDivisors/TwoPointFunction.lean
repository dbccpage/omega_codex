import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.NonIntegralValue
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_function_zero_pole_in_good_disc (h2 : M2) (hc : ModelConstantsStatement) (M : GaussModel b F) (T : Set M.SpecialFibrePlace) (Q Q' : HPlace Ω F) (w : M.SpecialFibrePlace)
    (hw : M.Gd w) (hwT : w ∈ T) (hQ : M.PlaceReducesTo₂ Q w) (hQ' : M.PlaceReducesTo₂ Q' w) (hQQ : Q ≠ Q')
    (ph : F) (E : HDiv Ω F) (e : HDiv κ (M.Fb w.1)) (hDph : IsPrincipalDivisorOf ph E) (hDe : IsPrincipalDivisorOf (M.red w.1 ph) e)
    (hphV : ∀ j, ph ∈ M.V j) (hEQ : E Q = -1) (polarization_condition : ∀ R, R ≠ Q → E R < 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T)
    (hew : e w.2 = -1) :
    ∃ Ef : HDiv Ω F, Ef ∈ Prin Ω F ∧ Ef Q = -1 ∧ Ef Q' = 1 ∧
      (∀ R, R ≠ Q → R ≠ Q' → Ef R ≠ 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T) ∧
      ∀ v, (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = 0 := by
  have hΩ : IsAlgClosed Ω := LtL_algClosed b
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
  obtain ⟨γ, hγ⟩ := ZeroSetFiniteness.val_ex M.ff.1 Q' (hreg Q' hQQ.symm w hwT hQ')
  have hγO := val_second_point_not_integral h2 hc M T Q Q' w hw hwT hQ hQ' hQQ ph E e hDph hDe hphV hEQ polarization_condition hew γ hγ
  have hγ0 : γ ≠ 0 := fun h => hγO (h ▸ b.O.zero_mem)
  have hγi : γ⁻¹ ∈ b.O := by
    rcases b.O.mem_or_inv_mem γ with h | h
    · exact absurd h hγO
    · exact h
  have hrγ : b.r ⟨γ⁻¹, hγi⟩ = 0 := by
    by_contra hne
    have : IsLocalHom b.r := b.ok.1.2.2
    have hu := isUnit_of_map_unit b.r _ (Ne.isUnit hne)
    have h1 : b.O.valuation γ⁻¹ = 1 := (b.O.valuation_eq_one_iff _).1 hu
    rw [map_inv₀, inv_eq_one] at h1
    exact hγO ((b.O.valuation_le_one_iff γ).1 h1.le)
  set c : F := algebraMap Ω F γ⁻¹ with hcdef
  set f : F := 1 - ph * c with hfdef
  have hcV : ∀ j, c ∈ M.V j := fun j => algebraMap_mem_V_of_mem_O M j hγi
  have hred : ∀ j, M.red j f = 1 := by
    intro j
    rw [hfdef, gaussModel_red_sub₂ M j (M.V j).one_mem (mul_mem (hphV j) (hcV j)),
      gaussModel_red_mul₄ M j (hphV j) (hcV j), hcdef, gaussModel_red_algebraMap M j hγi, hrγ, map_zero, mul_zero,
      gaussModel_red_one₃, sub_zero]
  have hf0 : f ≠ 0 := by
    intro h
    have h1 := hred w.1
    rw [h] at h1
    unfold GaussModel.red at h1
    rw [dif_pos (M.V w.1).zero_mem] at h1
    exact one_ne_zero (h1.symm.trans (map_zero _))
  obtain ⟨Ef, hEf⟩ := hdiv f hf0
  have hcR : ∀ R : HPlace Ω F, R.1.valuation c = 1 := fun R => DiscFunctionNormalization.cval R _ (inv_ne_zero hγ0)
  have hEfQ : Ef Q = -1 := by
    have hv1 : Q.1.valuation (ph * c) = Q.1.valuation ph := by rw [map_mul, hcR, mul_one]
    have hvf : Q.1.valuation f = Q.1.valuation ph := by
      rw [hfdef, Valuation.map_sub_eq_of_lt_right _ (by rw [hv1, map_one]; exact norms_le_uniformBound), hv1]
    rw [← hEQ]
    exact order_eq_of_valuation_eq hEf hDph.2 htQ hvf
  have hfe : f = (algebraMap Ω F γ - ph) * c := by
    rw [hfdef, hcdef, sub_mul, ← map_mul, mul_inv_cancel₀ hγ0, map_one]
  have hEfQ' : 1 ≤ Ef Q' := by
    obtain ⟨t, ht⟩ := hunif Q'
    refine (DivisorOrderValuation.valuation_lt_one_iff_ord_pos hEf Q' t ht).1 ?_
    rw [hfe, map_mul, hcR, mul_one, Valuation.map_sub_swap]
    exact hγ
  have hfR : ∀ R, R ≠ Q → ∀ v ∈ T, M.PlaceReducesTo₂ R v → 0 ≤ Ef R := by
    intro R hRQ v hv hRv
    obtain ⟨t, ht⟩ := hunif R
    exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hEf R t ht).1
      (R.1.sub_mem R.1.one_mem (R.1.mul_mem _ _ (hreg R hRQ v hv hRv) (R.2.1 _)))
  have hzero : ∀ v, (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = 0 := by
    intro v
    rw [degree_over_place_eq_sum_reduction_orders hc M f Ef ⟨hf0, hEf⟩ (fun _ => 0) (fun j => ⟨by rw [hred]; exact one_ne_zero,
      by rw [hred]; exact fun V t _ => by simp⟩) v]
    simp
  obtain ⟨r, hr0, hrs, hr⟩ := partial_sum_eq_add_add_nonneg Ef (fun R => M.PlaceReducesTo₂ R w) hQ hQ' hQQ
    (fun R h1 h2' _ => hfR R h2' w hwT h1)
  have hsw := hzero w
  rw [hrs, hEfQ] at hsw
  have hEfQ'1 : Ef Q' = 1 := by omega
  have hr00 : r = 0 := by omega
  refine ⟨Ef, ⟨f, hf0, hEf⟩, hEfQ, hEfQ'1, fun R h1 h2' h3 v hRv hvT => ?_, hzero⟩
  by_cases hvw : v = w
  · subst hvw
    exact h3 (hr hr00 R hRv h1 h2')
  · have hnn : ∀ R', M.PlaceReducesTo₂ R' v → 0 ≤ Ef R' := by
      intro R' hR'v
      have hR'Q : R' ≠ Q := by
        rintro rfl; exact hvw (eq_of_Ov_of_Gd h2 M hw hQ hR'v)
      exact hfR R' hR'Q v hvT hR'v
    exact h3 (coeff_eq_zero_of_partial_sum_eq_zero Ef (fun R => M.PlaceReducesTo₂ R v) hnn (hzero v) R hRv)

end
end PadicSections.G.LocalCurveModels
