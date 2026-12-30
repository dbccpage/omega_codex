module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Expansion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Product
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem abs_le_exponentTrace {m : SiegelIndex g → ℤ} (hm : IsAdmissibleExponent m) (p : SiegelIndex g) :
    |m p| ≤ exponentTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagIndex j) := fun j => by
    have h := hm (diagIndex j)
    change 2 * |m (diagIndex j)| ≤ m (diagIndex j) + m (diagIndex j) at h
    linarith [abs_nonneg (m (diagIndex j)), le_abs_self (m (diagIndex j))]
  have hle : ∀ j, m (diagIndex j) ≤ exponentTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem finite_admissible (D B : ℕ) :
    {q : {q : ℕ × (SiegelIndex g → ℤ) | IsAdmissibleExponent q.2} |
      q.1.1 ≤ D ∧ exponentTrace q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : SiegelIndex g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((abs_le_exponentTrace hm p).trans hB)⟩

private theorem exponentTrace_add (m m' : SiegelIndex g → ℤ) :
    exponentTrace (m + m') = exponentTrace m + exponentTrace m' := by
  simp [exponentTrace, Finset.sum_add_distrib]

private theorem seriesTerm_add (M d d' : ℕ) (m m' : SiegelIndex g → ℤ) (x : BaseIndex g → ℂ) :
    seriesTerm M (d + d') (m + m') x = seriesTerm M d m x * seriesTerm M d' m' x := by
  simp only [seriesTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem seriesCoeff_mul_eq_zero_of_lt {M : ℕ} (hM : 0 < M) {F G : BaseRing g} (hF : IsThetaSeries ⊤ M F)
    (hG : IsThetaSeries ⊤ M G) {B : ℤ} (h : ∀ d m, exponentTrace m < B → seriesCoeff M d m F = 0) :
    ∀ d m, exponentTrace m < B → seriesCoeff M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, dJ, mJ, aJ, -, hmJ, hfinJ, hGs⟩ := hG
  let S : Set (ℕ × (SiegelIndex g → ℤ)) := {q | IsAdmissibleExponent q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + dJ i.2 ≤ D ∧ exponentTrace (i.1.1.2 + mJ i.2) ≤ B}.Finite := by
    intro D B
    refine ((finite_admissible D B).prod (hfinJ D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := exponentTrace_nonneg q.2
    have h2 := exponentTrace_nonneg (hmJ j)
    rw [exponentTrace_add] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : baseOpen g,
      HasSum (fun i : S × J => seriesCoeff M i.1.1.1 i.1.1.2 F * aJ i.2 *
        seriesTerm M (i.1.1.1 + dJ i.2) (i.1.1.2 + mJ i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖seriesCoeff M i.1.1.1 i.1.1.2 F * aJ i.2 *
        seriesTerm M (i.1.1.1 + dJ i.2) (i.1.1.2 + mJ i.2) x.1‖ := by
    intro x
    obtain ⟨hFx, hFn⟩ := hF.hasSum_seriesCoeff hM x
    obtain ⟨hGx, hGn⟩ := hGs x
    have hsupp : Function.support
        (fun q : ℕ × (SiegelIndex g → ℤ) => seriesCoeff M q.1 q.2 F * seriesTerm M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra hqS
      refine hq ?_
      change seriesCoeff M q.1 q.2 F * seriesTerm M q.1 q.2 x.1 = 0
      rw [hF.seriesCoeff_eq_zero_of_not_admissible hM q.1 hqS, zero_mul]
    let fF : S → ℂ := fun q => seriesCoeff M q.1.1 q.1.2 F * seriesTerm M q.1.1 q.1.2 x.1
    let gG : J → ℂ := fun j => aJ j * seriesTerm M (dJ j) (mJ j) x.1
    have hFx' : HasSum fF (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr hFx
    have hFn' : Summable fun q => ‖fF q‖ := hFn.subtype S
    have hterm : ∀ i : S × J, seriesCoeff M i.1.1.1 i.1.1.2 F * aJ i.2 *
        seriesTerm M (i.1.1.1 + dJ i.2) (i.1.1.2 + mJ i.2) x.1 =
        seriesCoeff M i.1.1.1 i.1.1.2 F * seriesTerm M i.1.1.1 i.1.1.2 x.1 *
          (aJ i.2 * seriesTerm M (dJ i.2) (mJ i.2) x.1) := by
      intro i
      rw [seriesTerm_add]
      ring
    have hmul : HasSum (fun i : S × J => seriesCoeff M i.1.1.1 i.1.1.2 F * seriesTerm M i.1.1.1 i.1.1.2 x.1 *
        (aJ i.2 * seriesTerm M (dJ i.2) (mJ i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := fF) (g := gG) hFx' hGx (summable_mul_of_summable_norm (f := fF) (g := gG) hFn' hGn)
    have hnorm : Summable fun i : S × J => ‖seriesCoeff M i.1.1.1 i.1.1.2 F * seriesTerm M i.1.1.1 i.1.1.2 x.1 *
        (aJ i.2 * seriesTerm M (dJ i.2) (mJ i.2) x.1)‖ := Summable.mul_norm (f := fF) (g := gG) hFn' hGn
    have hv : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [hterm, hv]
    exact ⟨hmul, hnorm⟩
  rw [seriesCoeff_eq_tsum (I := S × J) hM (fun i => (i.1.2 : IsAdmissibleExponent i.1.1.2).add (hmJ i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := exponentTrace_nonneg (hmJ i.2)
    have htr := exponentTrace_add i.1.1.2 (mJ i.2)
    rw [hm] at htr
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem seriesCoeff_eq_zero_of_isFormOfDegree {M : ℕ} (hM : 0 < M) {F : BaseRing g} {d : ℕ}
    (hF : IsThetaSeries ⊤ M F) (hd : IsFormOfDegree d F) {d' : ℕ} (h : d' ≠ d) (m : SiegelIndex g → ℤ) :
    seriesCoeff M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with hc_def
  have hpt : ∀ v : ℝ × (SiegelIndex g → ℝ), coeffIntegrand M d' m F v =
      exp (c * v.1) * (f (baseMatrix (coeffPoint ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + coeffBase g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, coeffPoint_mem v⟩
    have hext : smoothRing.extend F (coeffPoint v) = F.1 ⟨coeffPoint v, coeffPoint_mem v⟩ :=
      smoothRing.extend_coe F ⟨_, coeffPoint_mem v⟩
    have hexp : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, hc_def]
      congr 1
      ring
    rw [coeffIntegrand, hext, hx, hexp]
    have hb : baseMatrix (coeffPoint v) = baseMatrix (coeffPoint ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (baseMatrix (coeffPoint v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), hc_def]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [seriesCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [hpt]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : SiegelIndex g → ℝ =>
      f (baseMatrix (coeffPoint ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + coeffBase g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end AbcNumberFields.ThetaHeights
