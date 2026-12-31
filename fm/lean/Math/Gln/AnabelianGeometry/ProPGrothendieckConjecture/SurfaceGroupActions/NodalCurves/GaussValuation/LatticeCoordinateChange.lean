import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem lat_max {K N : Type} [Field K] (O : ValuationSubring K) (f : N → K) (hf : {i | f i ≠ 0}.Finite) (h : ∃ i, f i ≠ 0) :
    ∃ i, f i ≠ 0 ∧ ∀ i', (f i)⁻¹ * f i' ∈ O := by
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image _ (fun i => O.valuation (f i)) hf h
  refine ⟨i, hi, fun i' => ?_⟩
  by_cases h0 : f i' = 0
  · simp [h0, O.zero_mem]
  have h1 := hm i' h0
  have hp : 0 < O.valuation (f i) := zero_lt_iff.2 (by simpa using hi)
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ hp, mul_one]
  exact h1

theorem lat_pure {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (O : ValuationSubring K) (φ : N → W →ₗ[K] K)
    (hf : ∀ w, {i | φ i w ≠ 0}.Finite) (hs : ∀ w, (∀ i, φ i w = 0) → w = 0) (n : ℕ) :
    ∀ U : Submodule K W, n ≤ Module.finrank K U → ∃ (p : Fin n → W) (e : Fin n → N), (∀ l, p l ∈ U) ∧ (∀ l i, φ i (p l) ∈ O) ∧
      ∀ l m, φ (e m) (p l) = if l = m then 1 else 0 := by
  induction n with
  | zero => exact fun U _ => ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0⟩
  | succ n ih =>
    intro U hU
    have hne : U ≠ ⊥ := by
      rintro rfl
      simp at hU
    obtain ⟨u, huU, hu0⟩ := (Submodule.ne_bot_iff U).1 hne
    obtain ⟨i, hi, hm⟩ := lat_max O (fun i => φ i u) (hf u) (by
      by_contra hc
      push Not at hc
      exact hu0 (hs u hc))
    have hr : n ≤ Module.finrank K (U ⊓ LinearMap.ker (φ i) : Submodule K W) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker (φ i))
      have h2 := Submodule.finrank_le (U ⊔ LinearMap.ker (φ i))
      have h3 := LinearMap.finrank_range_add_finrank_ker (φ i)
      have h4 := Submodule.finrank_le (LinearMap.range (φ i))
      rw [Module.finrank_self] at h4
      omega
    obtain ⟨q, e, hq, hO, hd⟩ := ih _ hr
    have hq0 : ∀ l, φ i (q l) = 0 := fun l => (hq l).2
    refine ⟨Fin.cons ((φ i u)⁻¹ • u - ∑ l, ((φ i u)⁻¹ * φ (e l) u) • q l) q, Fin.cons i e, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ fun l => (hq l).1
      exact U.sub_mem (U.smul_mem _ huU) (U.sum_mem fun l _ => U.smul_mem _ (hq l).1)
    · refine Fin.cases (fun i' => ?_) hO
      simp only [Fin.cons_zero, map_sub, map_smul, map_sum, smul_eq_mul]
      exact sub_mem (hm i') (sum_mem fun l _ => mul_mem (hm _) (hO _ _))
    · refine Fin.cases (Fin.cases ?_ fun m => ?_) fun l => Fin.cases ?_ fun m => ?_
      · simp [hq0, inv_mul_cancel₀ hi]
      · simp [hd, (Fin.succ_ne_zero m).symm]
      · simp [hq0, Fin.succ_ne_zero]
      · simp [hd]

theorem lat_aeval {K : Type} [Field K] (c ρ : K) (P : Polynomial K) :
    Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) P =
      algebraMap (Polynomial K) (RatFunc K) (P.comp ((Polynomial.X - Polynomial.C c) * Polynomial.C ρ⁻¹)) := by
  rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algebraMap_apply]
  congr 2
  simp [div_eq_mul_inv]

theorem lat_inj {K : Type} [Field K] (c ρ : K) (h : ρ ≠ 0) (P : Polynomial K)
    (hP : Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) P = 0) : P = 0 := by
  rw [lat_aeval, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hP
  have : (P.comp ((Polynomial.X - Polynomial.C c) * Polynomial.C ρ⁻¹)).comp (Polynomial.X * Polynomial.C ρ + Polynomial.C c) = P := by
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, mul_one, Polynomial.comp_X]
  rw [← this, hP, Polynomial.zero_comp]

theorem exists_aeval_affineCoord_eq_algebraMap {K : Type} [Field K] (c ρ : K) (h : ρ ≠ 0) (Q : Polynomial K) :
    ∃ P : Polynomial K, Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) P = algebraMap _ _ Q := by
  refine ⟨Q.comp (Polynomial.X * Polynomial.C ρ + Polynomial.C c), ?_⟩
  rw [lat_aeval, Polynomial.comp_assoc]
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, mul_one, Polynomial.comp_X]

end ProPGrothendieck.NodalCurveReduction
