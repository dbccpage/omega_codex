import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.FrobeniusEigenvalues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DimensionBound
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem exists_system_satake_eq_of_infinite_trace_eq (rt : Rts) (ok : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (mg : Mrg l C S) (A : Sat ka K (PadicAlgCl l))
    (hA : ∀ V : P ka K, V.1 ∉ S → IsOfFinOrder (A V).prod) (R : Sys C l S) (c1 : R.c = 1) (d1 : 1 ≤ R.d) (u : PadicAlgCl l) (u0 : u ≠ 0)
    (h : {e : ℕ | e.Prime ∧ ∃ t₁, ∀ t, t₁ ≤ t → ∀ x ∈ RationalChartPoints C S (e * t), A.av C (e * t) x = u ^ (e * t) * R.tr (e * t) x}.Infinite) :
    ∃ R' : Sys C l S, R'.c = 1 ∧ ∀ V : P ka K, V.1 ∉ S → R'.sat ka V = A V := by
  have dg : ∀ V : P ka K, 1 ≤ V.deg := FunctionFieldLFunctionRoots₂.one_le_place_deg ok.2.2.2.1
  have A0 : ∀ V : P ka K, V.1 ∉ S → 0 ∉ A V := fun V hV => by
    rw [← Multiset.prod_eq_zero_iff]; exact (hA V hV).isUnit.ne_zero
  have key : ∀ V : P ka K, V.1 ∉ S → ∀ z ∈ RationalChartPoints C S V.deg, ∀ s, ValuationLiesOverPoint C s z → below s = V.1 → A V = (R.ev V.deg z).map (u ^ V.deg * ·) := by
    intro V hV z hz s a b
    obtain ⟨-, r0, -, rp⟩ := ((av.2.2.2.2 R).1 _ (dg V) z hz).1 (c1 ▸ one_dvd _)
    have B0 : 0 ∉ (R.ev V.deg z).map (u ^ V.deg * ·) := by simp [u0, r0]
    refine (rt _ _ _ (A0 V hV) B0).1 (h.mono ?_)
    rintro e ⟨he, t₁, H⟩
    have z0 : ∀ M : Multiset (PadicAlgCl l), 0 ∉ M → 0 ∉ M.map (· ^ e) := fun M hM => by simp [hM]
    refine ⟨he, (rt _ _ _ (z0 _ (A0 V hV)) (z0 _ B0)).2 (t₁ + 1) fun i hi => ?_⟩
    have := H (V.deg * i) (by nlinarith [dg V]) z
    rw [mul_left_comm] at this
    have := this (((av.1 _ (dg V)).2 z hz).2.1 _)
    rw [av_eq_powerSum ok A _ a V b, Nat.mul_div_cancel_left _ (dg V), Sys.tr, rp _ (by nlinarith [he.pos]), ← Multiset.sum_map_mul_left] at this
    simpa only [Multiset.map_map, Function.comp_def, ← pow_mul, mul_pow, psm, mul_assoc] using this
  by_cases hV : ∃ V : P ka K, V.1 ∉ S
  swap
  · exact ⟨R, c1, fun V h => absurd ⟨V, h⟩ hV⟩
  have u1 : ‖u‖ = 1 := by
    obtain ⟨V, hV⟩ := hV
    obtain ⟨z, hz, s, a, b⟩ := av.2.1 V hV
    have := (hA V hV).norm_eq_one
    rw [key V hV z hz s a b, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', norm_mul, norm_prod_ev_eq_one, mul_one,
      (((av.2.2.2.2 R).1 _ (dg V) z hz).1 (c1 ▸ one_dvd _)).1, ← pow_mul, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by nlinarith [dg V])).1 this
  obtain ⟨R', c', -, -, -, H⟩ := mg.2.2 R u S u1 subset_rfl 1
  refine ⟨R', c'.trans c1, fun V hV => ?_⟩
  obtain ⟨z, hz, s, a, b⟩ := av.2.1 V hV
  refine (rt _ _ _ (zero_not_mem_sat R' V) (A0 V hV)).2 1 fun i hi => ?_
  have := (av.2.2.2.2 R').2 (c'.trans c1) (V.deg * i) (by nlinarith [dg V]) z (((av.1 _ (dg V)).2 z hz).2.1 _)
  rw [av_eq_powerSum ok _ _ a V b, Nat.mul_div_cancel_left _ (dg V), Sys.tr,
    (((av.2.2.2.2 R').1 _ (dg V) z hz).1 ((c'.trans c1) ▸ one_dvd _)).2.2.2 i hi, H _ (dg V) z hz] at this
  rw [key V hV z hz s a b]
  simpa [psm] using this.symm
end PadicSections.G.FunctionFieldLanglands
