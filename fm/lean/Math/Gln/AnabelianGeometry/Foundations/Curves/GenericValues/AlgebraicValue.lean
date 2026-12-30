import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.AlgebraicDependence

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem isAlgebraic_adjoin_placeValue (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (V : C.CurvePlace₂) {t : C.F} (htL : t ∈ C.FunctionSubfieldOver L) (htP : t ∈ V.1)
    (htc : t ∉ Set.range (algebraMap Ω C.F)) {f : C.F} (hfL : f ∈ C.FunctionSubfieldOver L) (hfP : f ∈ V.1) :
    IsAlgebraic (IntermediateField.adjoin L {C.vl V t}) (C.vl V f) := by
  obtain ⟨n, q, hqL, ⟨i1, hi1, hq1⟩, hrel⟩ := C.exists_polynomial_relation_coeff_mem hF L hLD htL hfL htc
  set a := C.vl V t with ha
  set M := IntermediateField.adjoin L {a} with hM
  have haM : a ∈ M := IntermediateField.mem_adjoin_simple_self L a
  set a' : M := ⟨a, haM⟩ with ha'
  have hLM : ∀ c ∈ L, c ∈ M := fun c hc =>
    IntermediateField.algebraMap_mem M (⟨c, hc⟩ : L)
  have hlift : ∀ i, ∃ Q : Polynomial M, Q.map (algebraMap M Ω) = q i := by
    intro i
    have hl : q i ∈ Polynomial.lifts (algebraMap M Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      exact ⟨⟨_, hLM _ (hqL i j)⟩, rfl⟩
    exact (Polynomial.mem_lifts _).1 hl
  choose Q hQ using hlift
  have hQ1 : Q i1 ≠ 0 := by
    rintro h
    apply hq1
    rw [← hQ i1, h, Polynomial.map_zero]
  set s := (Finset.range (n + 1)).filter (fun i => Q i ≠ 0) with hs
  have hi1s : i1 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi1), hQ1⟩
  obtain ⟨i0, hi0s, hmin⟩ := Finset.exists_min_image s (fun i => rootMultiplicity a' (Q i)) ⟨i1, hi1s⟩
  have hQ0 : Q i0 ≠ 0 := (Finset.mem_filter.1 hi0s).2
  have hi0r : i0 ∈ Finset.range (n + 1) := (Finset.mem_filter.1 hi0s).1
  set m := rootMultiplicity a' (Q i0) with hm
  have hmon : ((X - Polynomial.C a') ^ m).Monic := (monic_X_sub_C a').pow m
  have hdvd : ∀ i ∈ Finset.range (n + 1), (X - Polynomial.C a') ^ m ∣ Q i := by
    intro i hi
    by_cases h0 : Q i = 0
    · rw [h0]; exact dvd_zero _
    · exact (pow_dvd_pow _ (hmin i (Finset.mem_filter.2 ⟨hi, h0⟩))).trans
        (pow_rootMultiplicity_dvd _ _)
  set R : ℕ → Polynomial M := fun i => Q i /ₘ (X - Polynomial.C a') ^ m with hRdef
  have hR : ∀ i ∈ Finset.range (n + 1), Q i = (X - Polynomial.C a') ^ m * R i := by
    intro i hi
    have h := Polynomial.modByMonic_add_div (Q i) ((X - Polynomial.C a') ^ m)
    rw [(modByMonic_eq_zero_iff_dvd hmon).2 (hdvd i hi), zero_add] at h
    exact h.symm
  have hev : ∀ i ∈ Finset.range (n + 1), aeval t (q i) =
      (t - algebraMap Ω C.F a) ^ m * aeval t ((R i).map (algebraMap M Ω)) := by
    intro i hi
    rw [← hQ i, hR i hi, Polynomial.map_mul, map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, map_pow, map_sub, aeval_X, aeval_C]
    rfl
  have hne : (t - algebraMap Ω C.F a) ^ m ≠ 0 := by
    refine pow_ne_zero _ ?_
    intro h
    exact htc ⟨a, (sub_eq_zero.1 h).symm⟩
  have hrel2 : ∑ i ∈ Finset.range (n + 1), aeval t ((R i).map (algebraMap M Ω)) * f ^ i = 0 := by
    have h : (t - algebraMap Ω C.F a) ^ m *
        ∑ i ∈ Finset.range (n + 1), aeval t ((R i).map (algebraMap M Ω)) * f ^ i = 0 := by
      rw [← hrel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hev i hi, mul_assoc]
    exact (mul_eq_zero.1 h).resolve_left hne
  have hmemT : ∀ i ∈ Finset.range (n + 1),
      aeval t ((R i).map (algebraMap M Ω)) * f ^ i ∈ V.1 := fun i _ =>
    V.1.mul_mem _ _ (C.placeValue_aeval hF hΩ V htP _).1 (C.placeValue_pow₂ hF hΩ V hfP i).1
  have hvl := (C.placeValue_sum hF hΩ V _ _ hmemT).2
  rw [hrel2, C.placeValue_zero hF hΩ V] at hvl
  have hterm : ∀ i ∈ Finset.range (n + 1),
      C.vl V (aeval t ((R i).map (algebraMap M Ω)) * f ^ i) =
        algebraMap M Ω (aeval a' (R i)) * C.vl V f ^ i := by
    intro i _
    rw [C.placeValue_mul₃ hF hΩ V (C.placeValue_aeval hF hΩ V htP _).1
      (C.placeValue_pow₂ hF hΩ V hfP i).1, (C.placeValue_aeval hF hΩ V htP _).2,
      (C.placeValue_pow₂ hF hΩ V hfP i).2, Polynomial.aeval_map_algebraMap]
    congr 1
    exact Polynomial.aeval_algebraMap_apply Ω a' (R i)
  rw [Finset.sum_congr rfl hterm] at hvl
  set T : Polynomial Ω := ∑ i ∈ Finset.range (n + 1),
    monomial i (algebraMap M Ω (aeval a' (R i))) with hT
  have hTc : ∀ j, T.coeff j ∈ M := by
    intro j
    rw [hT, Polynomial.finsetSum_coeff]
    refine IntermediateField.sum_mem _ fun i _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (aeval a' (R i)).2
    · exact IntermediateField.zero_mem _
  have hT0 : T ≠ 0 := by
    intro h
    have h4 := congrArg (fun p : Polynomial Ω => p.coeff i0) h
    simp only [hT, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', hi0r, if_true] at h4
    have h5 : aeval a' (R i0) = 0 := by
      have := (FaithfulSMul.algebraMap_injective M Ω)
      exact this (by rw [h4, map_zero])
    apply Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a' hQ0
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h5
  refine isAlgebraic_of_coeff_mem_of_aeval_eq_zero M hTc hT0 ?_
  rw [hT, map_sum]
  simp only [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  exact hvl.symm

end Cv

end PadicSections.G.ThetaVarieties
