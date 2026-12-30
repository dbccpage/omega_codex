import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TermwiseTraces
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXdC
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem valuation_lt_one_iff_inv_not_mem₉ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  have e : A.valuation x * A.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  constructor
  · intro h hinv
    have h1 := (A.valuation_le_one_iff _).2 hinv
    have h2 := lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
    rw [e] at h2; exact lt_irrefl _ h2
  · intro h
    by_contra h'; push Not at h'
    apply h; apply (A.valuation_le_one_iff _).1
    by_contra h''; push Not at h''
    have h2 := lt_of_lt_of_le h'' (le_mul_of_one_le_left' h')
    rw [e] at h2; exact lt_irrefl _ h2
theorem place_value_of_comap {E : Type} [Field E] [Algebra Ω E] (p : F →ₐ[Ω] E) (Q : HPlace Ω F) (Q' : HPlace Ω E)
    (h : Q'.1.comap p.toRingHom = Q.1) {f : F} {c : Ω} (hv : Val Q f c) : Val Q' (p f) c := by
  show Q'.1.valuation (p f - algebraMap Ω E c) < 1
  have hv' : Q.1.valuation (f - algebraMap Ω F c) < 1 := hv
  have e : p f - algebraMap Ω E c = p (f - algebraMap Ω F c) := by rw [map_sub, AlgHom.commutes]
  rw [e]
  by_cases h0 : f - algebraMap Ω F c = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  · have h0' : p (f - algebraMap Ω F c) ≠ 0 := (map_ne_zero p).2 h0
    rw [valuation_lt_one_iff_inv_not_mem₉ _ h0']
    rw [valuation_lt_one_iff_inv_not_mem₉ _ h0, ← h] at hv'
    intro hm; apply hv'; rw [ValuationSubring.mem_comap]
    simpa [map_inv₀] using hm
theorem comap_eq_of_mem_support_pointPushforward (hΩ : IsAlgClosed Ω) (hF : IsFunField Ω F) {E : Type} [Field E] [Algebra Ω E] (hE : IsFunField Ω E)
    (p : F →ₐ[Ω] E) (Q : HPlace Ω F) (D' : HDiv Ω E) (hD : ZarhinThetaJacobians.IsDivisorPullback₂ p (Finsupp.single Q 1) D') (Q' : HPlace Ω E)
    (hQ' : Q' ∈ D'.support) : Q'.1.comap p.toRingHom = Q.1 := by
  have := hΩ
  let V := VBelowMap.placeBelowAlongEmbedding hF hE p Q'
  have hV1 : V.1 = Q'.1.comap p.toRingHom := rfl
  by_cases hVQ : V = Q
  · rw [← hV1, hVQ]
  · exfalso
    obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hF V
    obtain ⟨s, hs⟩ := SUnitFiniteGeneration.unif_ex hE Q'
    have h1 := hD Q' V t s hV1.symm ht hs
    rw [Finsupp.single_apply, if_neg (Ne.symm hVQ), zpow_zero] at h1
    have h2 : Q'.1.valuation s ^ (0 : ℤ) = Q'.1.valuation s ^ D' Q' := by rw [zpow_zero]; exact h1
    exact (Finsupp.mem_support_iff.1 hQ') (valuation_unif_zpow_inj₂ hs h2).symm
theorem self_mem_it (b : ConstantFieldWithResidueMap l Ω κ) (u : F) : u ∈ IntegralOverChart b u := by
  unfold IntegralOverChart
  simp only [Set.mem_ofPred_eq]
  have hm : u ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  exact isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (x := ⟨_, hm⟩)
theorem exists_val_param_of_ov (M : GaussModel b F) (w : M.SpecialFibrePlace) (hw : M.red w.1 M.t ∈ w.2.1) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q w) :
    ∃ c : b.O, Val Q M.t c.1 ∧ Val w.2 (M.red w.1 M.t) (b.r c) := by
  have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos hw]
  exact hQ M.t (by rw [hch]; exact self_mem_it b M.t)
theorem red_param_mem_and_val_of_ov (M : GaussModel b F) (w : M.SpecialFibrePlace) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q w) (c : b.O) (hc : Val Q M.t c.1) :
    M.red w.1 M.t ∈ w.2.1 ∧ Val w.2 (M.red w.1 M.t) (b.r c) := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V w.1) := (M.ff.2.2.2 _).2 ⟨w.1, rfl⟩
  have hv1 : (M.V w.1).valuation M.t = 1 := by simpa using hG.2 0 (b.O.zero_mem)
  have ht : M.t ∈ M.V w.1 := ((M.V w.1).valuation_le_one_iff _).1 hv1.le
  by_cases hw : M.red w.1 M.t ∈ w.2.1
  · obtain ⟨c', h1, h2⟩ := exists_val_param_of_ov M w hw Q hQ
    have e : c = c' := Subtype.ext (APEv.val_unique hc h1)
    subst e; exact ⟨hw, h2⟩
  · exfalso
    have hch : M.ch w = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hw]
    obtain ⟨c'', h1, h2⟩ := hQ M.t⁻¹ (by rw [hch]; exact self_mem_it b M.t⁻¹)
    have ht0 : M.t ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have hvi : (M.V w.1).valuation M.t⁻¹ = 1 := by rw [map_inv₀, hv1, inv_one]
    have hti : M.t⁻¹ ∈ M.V w.1 := ((M.V w.1).valuation_le_one_iff _).1 hvi.le
    have hmul : M.red w.1 M.t * M.red w.1 M.t⁻¹ = 1 := by
      rw [← gaussModel_red_mul₅ M w.1 ht hti, mul_inv_cancel₀ ht0, gaussModel_red_one₄]
    have hz : Val w.2 (M.red w.1 M.t⁻¹) 0 := by
      show w.2.1.valuation (M.red w.1 M.t⁻¹ - algebraMap κ (M.Fb w.1) 0) < 1
      rw [map_zero, sub_zero]
      by_contra hle; push Not at hle
      have h1' : 1 < w.2.1.valuation (M.red w.1 M.t) := by
        by_contra h'; push Not at h'; exact hw ((w.2.1.valuation_le_one_iff _).1 h')
      have h3 := lt_of_lt_of_le h1' (le_mul_of_one_le_right' hle)
      rw [← map_mul, hmul, map_one] at h3
      exact lt_irrefl _ h3
    have hr0 : b.r c'' = 0 := APEv.val_unique h2 hz
    have hm := APEv.val_mul hc h1
    rw [mul_inv_cancel₀ ht0] at hm
    have h11 : c.1 * c''.1 = 1 := APEv.val_unique hm (by simpa using APEv.val_const Q (1 : Ω))
    have hu : IsUnit c'' := isUnit_iff_exists_inv.2 ⟨c, Subtype.ext (by rw [mul_comm]; simpa using h11)⟩
    have h4 := hu.map b.r
    rw [hr0] at h4
    exact not_isUnit_zero h4
end PXdC
end PadicSections.G.LocalCurveModels
