import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.CodiscreteZeros
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

theorem hasProd_split {α : Type*} (f : α → ℂ) (S : Finset α) {x y : ℂ} (hx : HasProd f x)
    (hy : HasProd (fun v : {v // v ∉ S} => f v) y) : x = (∏ v ∈ S, f v) * y := by
  have h1 : HasProd (f ∘ ((↑) : (↑S : Set α) → α)) (∏ v ∈ S, f v) := S.hasProd f
  have h2 : HasProd (f ∘ ((↑) : ((↑S : Set α)ᶜ : Set α) → α)) y := hy
  exact hx.unique (h1.mul_compl h2)

theorem exists_inverseLFactor_ne_zero_of_lt_re {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) : ∃ c : ℝ, ∀ s : ℂ, c < s.re → V.WeilDeligneLFactorInv Φ s ≠ 0 := by
  obtain ⟨P, hP0, hP⟩ := ArtinGaloisProofs.GammaDeterminesLEpsilon.exists_polynomial_eval_zero_one_Linv_eq V Φ
  have hcont : ContinuousAt (fun z => P.eval z) 0 := P.continuous.continuousAt
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), P.eval z ≠ 0 := hcont.eventually_ne (by rw [hP0]; exact one_ne_zero)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hq1 : (1 : ℝ) < x.q := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm x.v
  have hq0 : (0 : ℝ) < x.q := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (by rw [div_lt_one hq0]; exact hq1 : (1 : ℝ) / x.q < 1)
  refine ⟨m, fun s hs => ?_⟩
  rw [hP]
  apply hball
  rw [dist_zero_right, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hq0), Complex.neg_re]
  calc (x.q : ℝ) ^ (-s.re) < (x.q : ℝ) ^ (-(m : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
    _ = (1 / (x.q : ℝ)) ^ m := by rw [Real.rpow_neg hq0.le, Real.rpow_natCast, one_div, inv_pow]
    _ < r := hm

section gam
theorem gammaC_inv_diff : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) := by
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have e : (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) =
      fun s => (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹ * (Complex.Gamma s)⁻¹ := by
    funext s; simp only [Complex.Gammaℂ, mul_inv]
  rw [e]
  refine (((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl h2))).inv fun s => ?_).mul
    Complex.differentiable_one_div_Gamma
  exact mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h2))

theorem gammaC_inv_ne {z : ℂ} (hz : 0 < z.re) : (Complex.Gammaℂ z)⁻¹ ≠ 0 := by
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine inv_ne_zero ?_
  unfold Complex.Gammaℂ
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h2)))
    (Complex.Gamma_ne_zero_of_re_pos hz)
end gam

section invLFactorInfinite
theorem invLFactorComplex_cons (c : ℤ × ℂ) (P : ArtinGalois.Par.ComplexParameter₅) (s : ℂ) :
    ArtinGalois.Par.invLFactorComplex (c ::ₘ P) s = (Complex.Gammaℂ (s + c.2 + (c.1.natAbs : ℂ) / 2))⁻¹ * ArtinGalois.Par.invLFactorComplex P s := by
  unfold ArtinGalois.Par.invLFactorComplex; rw [Multiset.map_cons, Multiset.prod_cons]

theorem invLFactorComplex_diff (P : ArtinGalois.Par.ComplexParameter₅) : Differentiable ℂ (ArtinGalois.Par.invLFactorComplex P) := by
  induction P using Multiset.induction_on with
  | empty =>
    rw [show ArtinGalois.Par.invLFactorComplex 0 = fun _ => 1 from funext fun s => by
      unfold ArtinGalois.Par.invLFactorComplex; rw [Multiset.map_zero, Multiset.prod_zero]]
    exact differentiable_const _
  | cons c P ih =>
    rw [show ArtinGalois.Par.invLFactorComplex (c ::ₘ P) = fun s => (Complex.Gammaℂ (s + c.2 + (c.1.natAbs : ℂ) / 2))⁻¹ *
      ArtinGalois.Par.invLFactorComplex P s from funext (invLFactorComplex_cons c P)]
    exact (gammaC_inv_diff.comp ((differentiable_id.add_const _).add_const _)).mul ih

theorem invLFactorComplex_far (P : ArtinGalois.Par.ComplexParameter₅) : ∃ B : ℝ, ∀ s : ℂ, B < s.re → ArtinGalois.Par.invLFactorComplex P s ≠ 0 := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, fun s _ => by unfold ArtinGalois.Par.invLFactorComplex; rw [Multiset.map_zero, Multiset.prod_zero]; exact one_ne_zero⟩
  | cons c P ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (|c.2.re| + 1), fun s hs => ?_⟩
    rw [invLFactorComplex_cons]
    refine mul_ne_zero (gammaC_inv_ne ?_) (hB s (lt_of_le_of_lt (le_max_left _ _) hs))
    have h1 := lt_of_le_of_lt (le_max_right _ _) hs
    have h2 : -|c.2.re| ≤ c.2.re := neg_abs_le _
    have h3 : (0 : ℝ) ≤ ((c.1.natAbs : ℂ) / 2).re := by
      rw [Complex.div_ofNat_re, Complex.natCast_re]; positivity
    simp only [Complex.add_re]
    linarith

variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem invLFactorInfinite_eq (φ : ArtinGalois.Par.Fam k) : ArtinGalois.Par.invLFactorInfinite φ = fun s =>
    ∏ w : NumberField.InfinitePlace k, ArtinGalois.Par.invLFactorComplex (φ.co w (NumberField.IsTotallyComplex.isComplex w)) s := by
  funext s
  unfold ArtinGalois.Par.invLFactorInfinite
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [dif_neg (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w))]

theorem invLFactorInfinite_diff (φ : ArtinGalois.Par.Fam k) : Differentiable ℂ (ArtinGalois.Par.invLFactorInfinite φ) := by
  rw [invLFactorInfinite_eq]
  have := Differentiable.finset_prod (u := (Finset.univ : Finset (NumberField.InfinitePlace k)))
    (fun w _ => invLFactorComplex_diff (φ.co w (NumberField.IsTotallyComplex.isComplex w)))
  have e : (fun s => ∏ w : NumberField.InfinitePlace k,
      ArtinGalois.Par.invLFactorComplex (φ.co w (NumberField.IsTotallyComplex.isComplex w)) s) =
      ∏ w : NumberField.InfinitePlace k, ArtinGalois.Par.invLFactorComplex (φ.co w (NumberField.IsTotallyComplex.isComplex w)) := by
    funext s; simp [Finset.prod_apply]
  rw [e]; exact this

theorem invLFactorInfinite_far (φ : ArtinGalois.Par.Fam k) : ∃ B : ℝ, ∀ s : ℂ, B < s.re → ArtinGalois.Par.invLFactorInfinite φ s ≠ 0 := by
  have h := fun w : NumberField.InfinitePlace k => invLFactorComplex_far (φ.co w (NumberField.IsTotallyComplex.isComplex w))
  choose B hB using h
  refine ⟨∑ w, max (B w) 0, fun s hs => ?_⟩
  rw [invLFactorInfinite_eq]
  refine Finset.prod_ne_zero_iff.2 fun w _ => hB w s ?_
  have : B w ≤ ∑ w, max (B w) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun w => max (B w) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ w))
  linarith
end invLFactorInfinite

end ArtinGaloisProofs.TensorFunctionalEquation
