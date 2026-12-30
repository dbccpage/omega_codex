import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PrescribedPolesStatement
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.PolarCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.PoleExists
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem existsFunctionPolarAtDiscCentre_holds : ExistsFunctionPolarAtDiscCentre := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X j n
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  have hdeg : ∀ V : HPlace Ω F, V.deg = 1 := fun V => (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1 V
  have htr : Transcendental Ω M.t⁻¹ := fun h => M.ff.2.1 (IsAlgebraic.inv_iff.mp h)
  obtain ⟨V, hVc, htV⟩ := PadicSections.V.exists_valuationSubring_notMem_of_transcendental htr
  have hVt : V ≠ ⊤ := fun h => by rw [h] at htV; exact htV (by simp)
  let Qs : HPlace Ω F := ⟨V, hVc, hVt⟩
  have hQs : ∀ j' z, ‖b.j z‖ < 1 → X.Q j' z ≠ Qs := by
    intro j' z hz he
    have hov : M.PlaceReducesTo₂ (X.Q j' z) (X.w j') := (((X.pt j' z hz).1 (X.Q j' z)).1 rfl).1
    have hit : M.t⁻¹ ∈ IntegralOverChart b (M.ch (X.w j')) := by
      rw [Q.DeL.chart_disc_point_eq_inv X j']
      exact isIntegral_algebraMap (R := Subring.closure (insert M.t⁻¹ (algebraMap Ω F '' (b.O : Set Ω))))
        (x := ⟨M.t⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩)
    obtain ⟨c, hc, -⟩ := hov _ hit
    have hc' : (X.Q j' z).1.valuation (M.t⁻¹ - algebraMap Ω F c) < 1 := hc
    have h1 : M.t⁻¹ - algebraMap Ω F c ∈ (X.Q j' z).1 := ((X.Q j' z).1.valuation_le_one_iff _).1 hc'.le
    have h2 : M.t⁻¹ ∈ (X.Q j' z).1 := by simpa using add_mem h1 ((X.Q j' z).2.1 c)
    rw [he] at h2
    exact htV h2
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  have h0 : ‖b.j 0‖ < 1 := by simp
  have hne : X.Q j 0 ≠ Qs := hQs j 0 h0
  let Dd : HDiv Ω F := Finsupp.single (X.Q j 0) ((n : ℤ) + 1) + Finsupp.single Qs (2 * (g : ℤ))
  have hDd : 2 * (g : ℤ) ≤ Dd.deg := by
    rw [divisor_deg_add₄, divisor_deg_single₃, divisor_deg_single₃, hdeg, hdeg]
    simp only [Nat.cast_one, mul_one]; omega
  obtain ⟨x, E, hE, hpos, hzero⟩ := hsec Dd hDd (X.Q j 0)
  have hEQ0 : E (X.Q j 0) = -((n : ℤ) + 1) := by
    have := hzero
    simp [Dd, hne] at this
    omega
  have hoff : ∀ P : HPlace Ω F, P ≠ X.Q j 0 → P ≠ Qs → 0 ≤ E P := by
    intro P h1 h2
    have := hpos P
    simpa [Dd, Finsupp.single_apply, Ne.symm h1, Ne.symm h2] using this
  have hmemQ : ∀ j' z, ‖b.j z‖ < 1 → X.Q j' z ≠ X.Q j 0 → x ∈ (X.Q j' z).1 := by
    intro j' z hz h1
    exact (Q.DeL.mem_place_iff_divisor_nonneg _ (X.pt j' z hz).2.1 hE.2).2 (hoff _ h1 (hQs j' z hz))
  have c1 : ∀ j', j' ≠ j → ∀ i < (0 : ℤ), S.C.co (X.ex x) j' i = 0 := by
    intro j' hj' i hi
    exact (Q.DeL.coeff_neg_eq_zero_iff_regular_on_disc X j' x).2 (fun z hz => hmemQ j' z hz (fun h => hj' (Q.DeL.discPlace_injective X hz h0 h).1)) i hi
  have hta : ∀ z, ‖b.j z‖ < 1 → X.ta j ∈ (X.Q j z).1 := by
    intro z hz
    have hv : Val (X.Q j z) (X.ta j) z := (((X.pt j z hz).1 (X.Q j z)).1 rfl).2
    have hv' : (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z) < 1 := hv
    simpa using add_mem (((X.Q j z).1.valuation_le_one_iff _).1 hv'.le) ((X.Q j z).2.1 z)
  have hu0 : IsUnif (X.Q j 0) (X.ta j) := by simpa using (X.pt j 0 h0).2.1
  have ha0 : (X.Q j 0).1.valuation (x * X.ta j ^ (n + 1)) = 1 := by
    rw [map_mul, map_pow, hE.2 _ _ hu0, hEQ0, ← zpow_natCast, ← zpow_add₀ (Q.DeL.isUnif_valuation_pos _ hu0).ne']
    have e : (-((n : ℤ) + 1) + ((n + 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
    rw [e, zpow_zero]
  have ha : ∀ z, ‖b.j z‖ < 1 → x * X.ta j ^ (n + 1) ∈ (X.Q j z).1 := by
    intro z hz
    by_cases hz0 : X.Q j z = X.Q j 0
    · rw [hz0]; exact ((X.Q j 0).1.valuation_le_one_iff _).1 ha0.le
    · exact mul_mem (hmemQ j z hz hz0) (pow_mem (hta z hz) _)
  have hna : ∀ m < (0 : ℤ), S.C.co (X.ex (x * X.ta j ^ (n + 1))) j m = 0 := (Q.DeL.coeff_neg_eq_zero_iff_regular_on_disc X j _).2 ha
  have hsh : ∀ m : ℤ, S.C.co (X.ex (x * X.ta j ^ (n + 1))) j m = S.C.co (X.ex x) j (m - ((n + 1 : ℕ) : ℤ)) := by
    intro m; rw [map_mul, map_pow]; exact Q.PoleBoundCriterion.coeff_mul_expansion_discParameter_pow X j _ (n + 1) m
  have c2 : ∀ i < -((n : ℤ) + 1), S.C.co (X.ex x) j i = 0 := by
    intro i hi
    have := hna (i + ((n + 1 : ℕ) : ℤ)) (by push_cast; omega)
    rw [hsh, add_sub_cancel_right] at this
    exact this
  have c3 : S.C.co (X.ex x) j (-((n : ℤ) + 1)) ≠ 0 := by
    obtain ⟨c, hc⟩ := Q.DeL.exists_value_of_deg_one (X.Q j 0) (hdeg _) (ha 0 h0)
    have hc0 : c ≠ 0 := by
      rintro rfl
      have hc' : (X.Q j 0).1.valuation (x * X.ta j ^ (n + 1) - algebraMap Ω F 0) < 1 := hc
      rw [map_zero, sub_zero, ha0] at hc'
      exact lt_irrefl _ hc'
    have hev := (X.pt j 0 h0).2.2.1 _ c hna hc
    have e0 : S.C.ev (X.ex (x * X.ta j ^ (n + 1))) j (b.j 0) = S.C.co (X.ex (x * X.ta j ^ (n + 1))) j 0 := by
      rw [map_zero]; unfold Lr.ev
      rw [tsum_eq_single 0 (fun m hm => by rw [zero_pow hm, mul_zero])]
      simp
    rw [e0, hsh, show ((0 : ℤ) - ((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) by push_cast; ring] at hev
    rw [← hev]; exact (map_ne_zero b.j).2 hc0
  exact ⟨x, c3, c2, c1⟩

theorem gapPartIndependentOfLift_holds : GapPartIndependentOfLift := gapPartIndependentOfLift_of_existsFunctionPolar existsFunctionPolarAtDiscCentre_holds

end PadicSections.G.LocalCurveModels
