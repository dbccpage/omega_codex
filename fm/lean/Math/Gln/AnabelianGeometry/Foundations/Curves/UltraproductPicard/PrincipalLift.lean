import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift

noncomputable section

namespace PadicSections
namespace G
namespace LiftedDivisorDegree

open B UltralimitFunctionField LimitDivisorLift

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S}

theorem deg_limit_place_eq_one (hdeg : ∀ i (V : HPlace (k i) (L i)), V.deg = 1) (h3 : A3 S pl)
    (W : HPlace (UP U k) S) : W.deg = 1 := by
  classical
  obtain ⟨P, rfl⟩ := h3.2.1 W
  apply deg_one_of
  intro x hx
  obtain ⟨f, hf, -, hfP⟩ := (h3.1 P x).1 hx
  let c : ∀ i, k i := fun i =>
    if h : f i ∈ (P i).1 then Classical.choose (resid (P i) (hdeg i _) (f i) h) else 0
  have hc : ∀ᶠ i in (U : Filter ℕ), (P i).1.valuation (algebraMap (k i) (L i) (c i) - f i) < 1 := by
    filter_upwards [hfP] with i hi
    simp only [c, dif_pos hi]
    exact Classical.choose_spec (resid (P i) (hdeg i _) (f i) hi)
  refine ⟨mk U c, ?_⟩
  have hyc : ((algebraMap (UP U k) S (mk U c) - x : S) : UP U L) =
      mk U (fun i => algebraMap (k i) (L i) (c i) - f i) := by
    show ((algebraMap (UP U k) S (mk U c) : S) : UP U L) - (x : UP U L) = _
    rw [← hf,
      show (fun i => algebraMap (k i) (L i) (c i) - f i) = piMap (k := k) (L := L) c - f from rfl,
      show mk U (piMap (k := k) (L := L) c - f) = mk U (piMap (k := k) (L := L) c) - mk U f from map_sub _ _ _]
    rfl
  set y : S := algebraMap (UP U k) S (mk U c) - x with hy
  by_cases hy0 : y = 0
  · rw [hy0, map_zero]
    exact zero_lt_one
  by_contra hlt
  have hle : 1 ≤ (pl P).1.valuation y := not_lt.1 hlt
  have hinv : y⁻¹ ∈ (pl P).1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hle
  obtain ⟨h, hh, -, hhP⟩ := (h3.1 P y⁻¹).1 hinv
  have hyU : (y : UP U L) ≠ 0 := fun e => hy0 (Subtype.ext e)
  have hm : mk U (h * fun i => algebraMap (k i) (L i) (c i) - f i) = mk U 1 := by
    rw [show mk U (h * fun i => algebraMap (k i) (L i) (c i) - f i) = mk U h * mk U (fun i => algebraMap (k i) (L i) (c i) - f i) from map_mul _ _ _, hh, ← hyc, IntermediateField.coe_inv, inv_mul_cancel₀ hyU]
    exact (map_one _).symm
  rw [LimitDivisorLift.mk_eq_iff] at hm
  obtain ⟨i, h1, h2, h3'⟩ := (hm.and (hc.and hhP)).exists
  have e : h i * (algebraMap (k i) (L i) (c i) - f i) = 1 := h1
  have hv := congrArg (P i).1.valuation e
  rw [map_mul, map_one] at hv
  have hhi : (P i).1.valuation (h i) ≤ 1 := ((P i).1.valuation_le_one_iff _).2 h3'
  have hh2 : (P i).1.valuation (h i) * (P i).1.valuation (algebraMap (k i) (L i) (c i) - f i) ≤
      (P i).1.valuation (algebraMap (k i) (L i) (c i) - f i) := mul_le_of_le_one_left' hhi
  rw [hv] at hh2
  exact absurd h2 (not_lt.2 hh2)

theorem deg_liftDivisor (hs : Function.Surjective pl) (hdegL : ∀ i (V : HPlace (k i) (L i)), V.deg = 1)
    (hdegS : ∀ W : HPlace (UP U k) S, W.deg = 1) (D : HDiv (UP U k) S) (i : ℕ) :
    HDiv.deg (liftDivisor hs D i) = HDiv.deg D := by
  rw [DivisorDegreeElementary.deg_eq_sum (hdegL i), DivisorDegreeElementary.deg_eq_sum hdegS, liftDivisor,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem eventually_liftD_mem_prin (hs : Function.Surjective pl) (h4 : A4 S pl) {D : HDiv (UP U k) S}
    (hD : D ∈ Prin (UP U k) S) : ∀ᶠ i in (U : Filter ℕ), liftDivisor hs D i ∈ Prin (k i) (L i) := by
  obtain ⟨r, P, n, hPn, hi⟩ := exists_divLim_eq_and_divAt_eq_liftDivisor hs D
  obtain ⟨f, hf0, hfD⟩ := hD
  obtain ⟨a1, a2⟩ := DivisorDegreeElementary.inRiemannRoch_of_isDivOf hfD
  have m1 : f ∈ LSp (divLim pl P (-n)) := by
    rw [divLim_neg, hPn]
    exact Submodule.subset_span a1
  have m2 : f⁻¹ ∈ LSp (divLim pl P n) := by
    rw [hPn]
    exact Submodule.subset_span a2
  obtain ⟨φ, hφ, hφL⟩ := ((h4 r P (-n)).1 f).1 m1
  obtain ⟨ψ, hψ, hψL⟩ := ((h4 r P n).1 f⁻¹).1 m2
  have hf0' : (f : UP U L) ≠ 0 := fun e => hf0 (Subtype.ext e)
  have hm : mk U (φ * ψ) = mk U 1 := by
    rw [show mk U (φ * ψ) = mk U φ * mk U ψ from map_mul _ _ _, hφ, hψ, IntermediateField.coe_inv, mul_inv_cancel₀ hf0']
    exact (map_one _).symm
  rw [LimitDivisorLift.mk_eq_iff] at hm
  filter_upwards [hm, hφL, hψL] with i h1 h2 h3
  have e : φ i * ψ i = 1 := h1
  have hφ0 : φ i ≠ 0 := left_ne_zero_of_mul_eq_one e
  have hψ' : ψ i = (φ i)⁻¹ := eq_inv_of_mul_eq_one_right e
  rw [divAt_neg] at h2
  refine ⟨φ i, hφ0, ?_⟩
  rw [← hi i]
  refine DivisorDegreeElementary.isDivOf_of_inRiemannRoch hφ0 (DivisorDegreeElementary.inRiemannRoch_of_mem h2) ?_
  rw [← hψ']
  exact DivisorDegreeElementary.inRiemannRoch_of_mem h3

theorem mem_prin_of_lift (hs : Function.Surjective pl) (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U)
    (h4 : A4 S pl)
    (hfd : ∀ i (f : L i) (r : ℕ) (Q : Fin r → HPlace (k i) (L i)) (n : Fin r → ℤ), f ≠ 0 →
      IsDivOf (k i) (L i) f (∑ j, Finsupp.single (Q j) (n j)) → (functionDegree₂ (k i) (L i) f : ℤ) ≤ ∑ j, |n j|)
    {D : HDiv (UP U k) S} (hD : ∀ᶠ i in (U : Filter ℕ), liftDivisor hs D i ∈ Prin (k i) (L i)) :
    D ∈ Prin (UP U k) S := by
  classical
  obtain ⟨r, P, n, hPn, hi⟩ := exists_divLim_eq_and_divAt_eq_liftDivisor hs D
  let φ : ∀ i, L i := fun i =>
    if h : liftDivisor hs D i ∈ Prin (k i) (L i) then Classical.choose h else 1
  have hφ : ∀ᶠ i in (U : Filter ℕ), φ i ≠ 0 ∧ IsDivOf (k i) (L i) (φ i) (divAt P n i) := by
    filter_upwards [hD] with i h
    simp only [φ, dif_pos h]
    rw [hi i]
    exact Classical.choose_spec h
  have hb : ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (φ i) ≤ (∑ j, |n j|).toNat := by
    filter_upwards [hφ] with i h
    have := hfd i (φ i) r (fun j => P j i) n h.1 h.2
    omega
  have hmem : mk U φ ∈ S := by
    rw [← SetLike.mem_coe, hS]
    exact ⟨φ, rfl, _, hb⟩
  let x : S := ⟨mk U φ, hmem⟩
  have hx0 : x ≠ 0 := by
    intro e
    have e' : mk U φ = 0 := congrArg Subtype.val e
    rw [mk_eq_zero] at e'
    obtain ⟨i, h1, h2⟩ := (e'.and hφ).exists
    exact h2.1 h1
  have m1 : x ∈ LSp (divLim pl P (-n)) := by
    refine ((h4 r P (-n)).1 x).2 ⟨φ, rfl, ?_⟩
    filter_upwards [hφ] with i h
    rw [divAt_neg]
    exact Submodule.subset_span (DivisorDegreeElementary.inRiemannRoch_of_isDivOf h.2).1
  have m2 : x⁻¹ ∈ LSp (divLim pl P n) := by
    refine ((h4 r P n).1 x⁻¹).2 ⟨fun i => (φ i)⁻¹, ?_, ?_⟩
    · rw [IntermediateField.coe_inv]
      exact mk_inv φ (hφ.mono fun i h => h.1)
    · filter_upwards [hφ] with i h
      exact Submodule.subset_span (DivisorDegreeElementary.inRiemannRoch_of_isDivOf h.2).2
  rw [divLim_neg, hPn] at m1
  rw [hPn] at m2
  exact ⟨x, hx0, DivisorDegreeElementary.isDivOf_of_inRiemannRoch hx0 (DivisorDegreeElementary.inRiemannRoch_of_mem m1) (DivisorDegreeElementary.inRiemannRoch_of_mem m2)⟩

end LiftedDivisorDegree
end G
end PadicSections
