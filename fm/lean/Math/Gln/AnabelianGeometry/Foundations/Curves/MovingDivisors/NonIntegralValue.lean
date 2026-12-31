import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.EqualOrders
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem val_second_point_not_integral (h2 : M2) (hc : ModelConstantsStatement) (M : GaussModel b F) (T : Set M.SpecialFibrePlace) (Q Q' : HPlace Ω F) (w : M.SpecialFibrePlace)
    (hw : M.Gd w) (hwT : w ∈ T) (hQ : M.PlaceReducesTo₂ Q w) (hQ' : M.PlaceReducesTo₂ Q' w) (hQQ : Q ≠ Q')
    (ph : F) (E : HDiv Ω F) (e : HDiv κ (M.Fb w.1)) (hDph : IsPrincipalDivisorOf ph E) (hDe : IsPrincipalDivisorOf (M.red w.1 ph) e)
    (hphV : ∀ j, ph ∈ M.V j) (hEQ : E Q = -1) (polarization_condition : ∀ R, R ≠ Q → E R < 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T)
    (hew : e w.2 = -1) (γ : Ω) (hγ : Val Q' ph γ) : γ ∉ b.O := by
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
  intro hγO
  set g : F := ph - algebraMap Ω F γ with hg
  have hvg : Q.1.valuation g = Q.1.valuation ph := by
    have hc1 : Q.1.valuation (algebraMap Ω F γ) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 γ)
    rw [hg, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right _ (lt_of_le_of_lt hc1 norms_le_uniformBound)]
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvg; rw [← hvg] at norms_le_uniformBound; exact absurd norms_le_uniformBound (by simp)
  obtain ⟨Eg, hEg⟩ := hdiv g hg0
  have hEgQ : Eg Q = -1 := by
    have h1 := hEg Q tQ htQ
    rw [hvg, hvph] at h1
    have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ htQ _ _).1 h1.le
    have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ htQ _ _).1 h1.ge
    omega
  have hEgQ' : 1 ≤ Eg Q' := by
    obtain ⟨t, ht⟩ := hunif Q'
    exact (DivisorOrderValuation.valuation_lt_one_iff_ord_pos hEg Q' t ht).1 hγ
  have hEgnn : ∀ R, M.PlaceReducesTo₂ R w → R ≠ Q → R ≠ Q' → 0 ≤ Eg R := by
    intro R hRw hRQ _
    obtain ⟨t, ht⟩ := hunif R
    exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hEg R t ht).1 (R.1.sub_mem (hreg R hRQ w hwT hRw) (R.2.1 γ))
  obtain ⟨r, hr0, hrs, -⟩ := partial_sum_eq_add_add_nonneg Eg (fun R => M.PlaceReducesTo₂ R w) hQ hQ' hQQ hEgnn
  have hγV : ∀ j, algebraMap Ω F γ ∈ M.V j := fun j => algebraMap_mem_V_of_mem_O M j hγO
  have hredg : M.red w.1 g = M.red w.1 ph - algebraMap κ (M.Fb w.1) (b.r ⟨γ, hγO⟩) := by
    rw [hg, gaussModel_red_sub₂ M w.1 (hphV w.1) (hγV w.1), gaussModel_red_algebraMap M w.1 hγO]
  obtain ⟨s, hs⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex (M.rd w.1).1 w.2
  have hvr : w.2.1.valuation (M.red w.1 ph) = w.2.1.valuation s ^ (-1 : ℤ) := by rw [hDe.2 w.2 s hs, hew]
  have hbigr : 1 < w.2.1.valuation (M.red w.1 ph) := by
    rw [hvr, zpow_neg_one]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs), hs.1⟩
  have hvrg : w.2.1.valuation (M.red w.1 g) = w.2.1.valuation (M.red w.1 ph) := by
    have hc1 : w.2.1.valuation (algebraMap κ (M.Fb w.1) (b.r ⟨γ, hγO⟩)) ≤ 1 :=
      (w.2.1.valuation_le_one_iff _).2 (w.2.2.1 _)
    rw [hredg, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right _ (lt_of_le_of_lt hc1 hbigr)]
  have hrg0 : M.red w.1 g ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvrg; rw [← hvrg] at hbigr; exact absurd hbigr (by simp)
  have hcx : ∀ j, ∃ c : Ω, M.red j (algebraMap Ω F c * g) ≠ 0 ∧ (j = w.1 → c = 1) := by
    intro j
    by_cases hj : j = w.1
    · subst hj; exact ⟨1, by rw [map_one, one_mul]; exact hrg0, fun _ => rfl⟩
    · obtain ⟨c, hc1⟩ := LtL_holds M j g hg0
      refine ⟨c, ?_, fun h => absurd h hj⟩
      have hm : algebraMap Ω F c * g ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 hc1.le
      unfold GaussModel.red
      rw [dif_pos hm]
      have hu : IsUnit (⟨_, hm⟩ : M.V j) := ((M.V j).valuation_eq_one_iff _).2 hc1
      exact (hu.map (M.R j)).ne_zero
  choose c hc0 hc1 using hcx
  have hex : ∀ j, ∃ D : HDiv κ (M.Fb j), IsPrincipalDivisorOf (M.red j (algebraMap Ω F (c j) * g)) D := by
    intro j
    obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base κ (M.Fb j) (M.rd j).1).2.2.1 _ (hc0 j)
    exact ⟨D, hc0 j, hD⟩
  choose E' hE' using hex
  have hcn := degree_over_good_place_eq_order_scaled hc h2 M g Eg ⟨hg0, hEg⟩ c E' hE' w hw
  have hE'w : E' w.1 w.2 = -1 := by
    have hcw : c w.1 = 1 := hc1 w.1 rfl
    have hD := (hE' w.1).2
    rw [hcw, map_one, one_mul] at hD
    rw [← hew]
    exact (order_eq_of_valuation_eq hDe.2 hD hs hvrg.symm).symm
  rw [hE'w, hrs, hEgQ] at hcn
  omega

end
end PadicSections.G.LocalCurveModels
