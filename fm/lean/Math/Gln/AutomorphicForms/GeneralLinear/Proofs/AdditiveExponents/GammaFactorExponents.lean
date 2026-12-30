import Gln.AutomorphicForms.GeneralLinear.Proofs.AdditiveExponents.ExponentialPolynomials

open Filter Complex Polynomial
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorExponentEquality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.GammaFactorMultisetShift

def ka : ℂ := -(1 / (4 * (Real.pi : ℂ) ^ 2))

theorem ka0 : ka ≠ 0 := by
  have := pi0
  simp [ka, this]

theorem pE (L : Multiset CharacterEntry) (s : ℂ) : (L.map fun x => -((s + x.2) * (s + x.2 + 1)) / (2 * Real.pi) ^ 2).prod = ka ^ Multiset.card L * (WW L).eval s := by
  rw [ka, ← prod_mul_prod_eq_rootPolynomial_eval, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [pq]; ring

theorem fin (R T : Multiset CharacterEntry) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (P : C A * WW R = C B * WW T) : R.map Prod.snd = T.map Prod.snd := by
  have rt := congrArg roots P
  rw [roots_C_mul _ hA, roots_C_mul _ hB] at rt
  unfold WW at rt
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at rt
  have := shift (R.map fun x => -x.2) (T.map fun x => -x.2) (by
    rw [Multiset.map_map, Multiset.map_map]
    exact rt)
  refine Multiset.map_injective neg_injective ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact this

theorem step (hrec : FunctionalEquationLevel.St_rec) (R T : Multiset CharacterEntry) (z : ℂ → ℂ) (b : ℂ)
    (h : ∀ s : ℂ, GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * z (1 - s) = exp (b * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ T s)) (s : ℂ) (hs : ∀ x ∈ R + T, (s + x.2).im ≠ 0) :
    ka ^ Multiset.card R * (WW R).eval s * z (1 - (s + 2)) = exp (b * 2) * (ka ^ Multiset.card T * (WW T).eval s) * z (1 - s) := by
  have hs2 : ∀ x ∈ R + T, (s + 2 + x.2).im ≠ 0 := fun x hx => by
    have := hs x hx
    simpa using this
  have n1 := ER_ne_zero_of_im_ne_zero R s fun x hx => hs x (Multiset.mem_add.2 (Or.inl hx))
  have n2 := EL_ne_zero_of_im_ne_zero T s fun x hx => hs x (Multiset.mem_add.2 (Or.inr hx))
  have n3 := EL_ne_zero_of_im_ne_zero R (s + 2) fun x hx => hs2 x (Multiset.mem_add.2 (Or.inl hx))
  have n4 := EL_ne_zero_of_im_ne_zero T (s + 2) fun x hx => hs2 x (Multiset.mem_add.2 (Or.inr hx))
  have h0 := h s
  have h2 := h (s + 2)
  have rR := hrec R s
  have rT := hrec T s
  rw [pE] at rR rT
  rw [mul_add, Complex.exp_add] at h2
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n3 n4)) ?_
  linear_combination (-(GaussianGammaProductLeft ℝ T s * GaussianGammaProductLeft ℝ T (s + 2) * z (1 - (s + 2)))) * rR + GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ T s * h2 +
    exp (b * s) * exp (b * 2) * GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ R (s + 2) * rT - exp (b * 2) * (ka ^ Multiset.card T * (WW T).eval s) * GaussianGammaProductLeft ℝ R (s + 2) * GaussianGammaProductLeft ℝ T (s + 2) * h0

theorem main : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → EisensteinSums.RealGammaFactorsNoZerosFar → FunctionalEquationLevel.St_rec → AdditiveExponents.GammaFactorIdentityDeterminesExponents := by
  intro _ _ hrec R T z b ⟨N, c, d, hz⟩ h
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ((R + T).map fun x => -x.2.im).toFinset
  have hy' : ∀ x ∈ R + T, ∀ t : ℝ, ((t : ℂ) + y * I + x.2).im ≠ 0 := fun x hx t h0 => by
    refine hy (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨x, hx, ?_⟩))
    simp at h0
    linarith
  set w : ℂ := y * I with hw
  set Q : ℝ → ℂ[X] := fun δ => (C (exp (2 * δ)) * (C (ka ^ Multiset.card R) * WW R) - C (exp (b * 2)) * (C (ka ^ Multiset.card T) * WW T)).comp (X + C w) with hQ
  have H : ∀ x : ℝ, ∑ j ∈ Finset.univ, (c j * exp (d j * (1 - w))) * (Q (-d j)).eval (x : ℂ) * exp (((-d j : ℝ) : ℂ) * x) = 0 := fun x => by
    have := step hrec R T z b h ((x : ℂ) + w) fun u hu => hy' u hu x
    rw [hz, hz, Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : exp (d j * (1 - ((x : ℂ) + w))) = exp (d j * (1 - w)) * exp (((-d j : ℝ) : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : exp (d j * (1 - ((x : ℂ) + w + 2))) = exp (d j * (1 - w)) * exp (((-d j : ℝ) : ℂ) * x) * exp (2 * ((-d j : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]
    simp only [hQ, eval_comp, eval_sub, eval_mul, eval_C, eval_add, eval_X]
    ring
  by_cases hex : ∃ j, Q (-d j) = 0
  · obtain ⟨j, hj⟩ := hex
    refine fin R T (exp (2 * ((-d j : ℝ) : ℂ)) * ka ^ Multiset.card R) (exp (b * 2) * ka ^ Multiset.card T) (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ ka0))
      (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ ka0)) ?_
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (t : ℂ) + w)
      (fun a b hab => by simpa using hab) fun t => ?_)
    have := congrArg (eval (t : ℂ)) hj
    simp only [hQ, eval_comp, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_zero] at this
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C]
    linear_combination this
  · exfalso
    have k := core Q (fun j => c j * exp (d j * (1 - w))) (fun j => -d j) Finset.univ (fun j _ hj => hex ⟨j, hj⟩) H 0
    have z0 : z (1 - w) = 0 := by
      rw [hz, ← k]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_zero, Complex.exp_zero, mul_one]
    have hs : ∀ x ∈ R + T, (w + x.2).im ≠ 0 := fun x hx => by
      have := hy' x hx 0
      rwa [Complex.ofReal_zero, zero_add] at this
    have h0 := h w
    rw [z0, mul_zero] at h0
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (EL_ne_zero_of_im_ne_zero R w fun x hx => hs x (Multiset.mem_add.2 (Or.inl hx)))
      (ER_ne_zero_of_im_ne_zero T w fun x hx => hs x (Multiset.mem_add.2 (Or.inr hx)))) h0.symm

end GeneralLinearForms.Proofs₂.GammaFactorExponentEquality
