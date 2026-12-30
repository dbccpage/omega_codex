import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.ProductRationality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.PolynomialInverse

open MvPolynomial

noncomputable section

theorem gaussCompletionMoments_lemma5 {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial σ S) (h : ∀ m, P.coeff m ∈ Set.range f) :
    ∃ Q : MvPolynomial σ R, MvPolynomial.map f Q = P := by
  have hP : P ∈ Set.range (MvPolynomial.map f) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact h m
  exact hP

theorem gaussCompletionMoments_lemma4 {H : Type*} [Field H] (F : Subfield H) {Y : Type*} [Fintype Y] {n : ℕ}
    (u : Y → Fin n → H) (a : Fin n) (ha : ∀ y, u y a = 1)
    (hΦ : ∀ m, (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) :
        MvPolynomial (Fin n) H).coeff m ∈ F) (k : Fin n) :
    ∏ y, (Polynomial.X - Polynomial.C (u y k)) ∈ Polynomial.lifts F.subtype := by
  by_cases hk : k = a
  · subst hk
    refine Subsemiring.prod_mem _ fun y _ => ?_
    have e : (Polynomial.X - Polynomial.C (u y k) : Polynomial H) =
        Polynomial.X + Polynomial.C (F.subtype (-1)) := by
      rw [ha]
      simp only [map_neg, map_one, sub_eq_add_neg]
    rw [e]
    exact add_mem (Polynomial.X_mem_lifts _) (Polynomial.C_mem_lifts _ _)
  · let g : Fin n → Polynomial H := fun l =>
      if l = a then Polynomial.X else if l = k then Polynomial.C (F.subtype (-1)) else 0
    have hg : ∀ l, g l ∈ Polynomial.lifts F.subtype := by
      intro l
      simp only [g]
      split_ifs
      · exact Polynomial.X_mem_lifts _
      · exact Polynomial.C_mem_lifts _ _
      · exact zero_mem _
    have key : ∏ y, (Polynomial.X - Polynomial.C (u y k)) =
        MvPolynomial.eval₂Hom Polynomial.C g
          (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [map_sum, Fintype.sum_eq_add a k (Ne.symm hk)]
      · simp [g, hk, ha]
        ring
      · intro l hl
        simp [g, hl.1, hl.2]
    rw [key]
    set Φ := (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) : MvPolynomial (Fin n) H)
      with hΦdef
    rw [Φ.as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    refine mul_mem ?_ ?_
    · exact Polynomial.C_mem_lifts F.subtype ⟨_, hΦ m⟩
    · exact prod_mem fun l _ => pow_mem (hg l) _

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]

theorem gaussCompletionMoments_lemma3 (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (h : isMomentData K d HH D' u M x 0) (y : Y) (j : Fin (d + 1)) :
    ∃ p : Polynomial (MvRationalFunctionField K d), p ≠ 0 ∧ (p.map (ratFuncToExtension K d HH)).eval (u y j) = 0 := by
  have hu0 := h.2.2.1
  have hΦ : ∀ m, (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) :
      MvPolynomial (Fin (d + 1)) HH).coeff m ∈ (ratFuncToExtension K d HH).fieldRange := fun m => by
    obtain ⟨r, hr⟩ := exists_rationalFunction_eq_coeff_prod_linear_forms hK D' u M x h m
    rw [hr]
    exact RingHom.mem_fieldRange_self _ r
  have hl := gaussCompletionMoments_lemma4 _ u 0 hu0 hΦ j
  rw [Polynomial.lifts_iff_coeff_lifts] at hl
  have hl' : ∏ y, (Polynomial.X - Polynomial.C (u y j)) ∈ Polynomial.lifts (ratFuncToExtension K d HH) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := hl i
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp c.2
    exact ⟨r, hr.trans hc⟩
  obtain ⟨p, hp⟩ := (Polynomial.lifts_iff_set_range _).mp hl'
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    rw [hp0, Polynomial.map_zero] at hp
    exact (Polynomial.monic_prod_of_monic _ _ fun y _ => Polynomial.monic_X_sub_C _).ne_zero
      hp.symm
  · rw [hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)

set_option maxHeartbeats 1000000 in
theorem gaussCompletionMoments_lemma6 (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (h : isMomentData K d HH D' u M x 0)
    (μ : MvPolynomial (Fin (d + 1)) (GaussCompletion K d))
    (hμ : ∀ m, μ.coeff m ∈ Set.range (toGaussCompletion K d)) (a : Fin (d + 1)) :
    ∃ s ∈ adjoinOmittedVarField (K := K) a,
      ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ = algebraMap _ HH s := by
  classical
  have hu0 := h.2.2.1
  have hne := h.2.2.2.1
  have h' := momentData_normalise_coordinate D' u M x h a
  have hua : ∀ y, u y a ≠ 0 := fun y => hne y a
  have hΦ := coeff_prod_linear_form_mem_adjoinOmittedVarField hK D' _ _ x a h'
  have hint : ∀ k, ∃ P : Polynomial HH, P.Monic ∧
      (∀ i, P.coeff i ∈ (adjoinOmittedVarField (K := K) a).map (algebraMap (GaussCompletion K d) HH)) ∧
      ∀ y, P.eval (u y k / u y a) = 0 := by
    intro k
    have hl := gaussCompletionMoments_lemma4 _ (fun y k => u y k / u y a) a h'.2.2.1 hΦ k
    rw [Polynomial.lifts_iff_coeff_lifts] at hl
    refine ⟨∏ y, (Polynomial.X - Polynomial.C (u y k / u y a)),
      Polynomial.monic_prod_of_monic _ _ fun y _ => Polynomial.monic_X_sub_C _,
      fun i => ?_, fun y => ?_⟩
    · obtain ⟨c, hc⟩ := hl i
      rw [← hc]
      exact c.2
    · rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
  obtain ⟨hh, hhF, hhe⟩ := exists_mvPolynomial_inverse_coordinate_on_finite _ (fun y k => u y k / u y a) hint 0
    (fun y => h'.2.2.2.1 y 0)
  have hhv : ∀ y, MvPolynomial.eval (fun k => u y k / u y a) hh = u y a := by
    intro y
    have e := hhe y
    simp only [hu0] at e
    have := hua y
    field_simp at e
    exact e
  let φ : adjoinOmittedVarField (K := K) a →+* HH :=
    (algebraMap (GaussCompletion K d) HH).comp (adjoinOmittedVarField (K := K) a).subtype
  have hhR : ∀ m, hh.coeff m ∈ Set.range φ := fun m => by
    obtain ⟨t, ht, hte⟩ := Subfield.mem_map.mp (hhF m)
    exact ⟨⟨t, ht⟩, hte⟩
  obtain ⟨hF, rfl⟩ := gaussCompletionMoments_lemma5 φ hh hhR
  have hμR : ∀ m, μ.coeff m ∈ Set.range (adjoinOmittedVarField (K := K) a).subtype := fun m => by
    obtain ⟨r, hr⟩ := hμ m
    exact ⟨⟨μ.coeff m, by rw [← hr]; exact rationalFunction_mem_adjoinOmittedVarField a r⟩, rfl⟩
  obtain ⟨μF, hμF⟩ := gaussCompletionMoments_lemma5 _ μ hμR
  let νF : MvPolynomial (Fin (d + 1)) (adjoinOmittedVarField (K := K) a) :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.bind₁ (fun k => hF * MvPolynomial.X k) μF
  obtain ⟨s, hs, hse⟩ := moment_mem_adjoinOmittedVarField_of_coeff_mem hK D' _ _ x a h'
    (MvPolynomial.map (adjoinOmittedVarField (K := K) a).subtype νF)
    (fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact SetLike.coe_mem _)
  refine ⟨s, hs, ?_⟩
  rw [← hse]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hμF, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
  have hv := hhv y
  rw [MvPolynomial.eval_map] at hv
  have hfun : (fun k => MvPolynomial.eval₂Hom φ (fun k => u y k / u y a)
      (hF * MvPolynomial.X k)) = u y := by
    funext k
    rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom, hv]
    have := hua y
    field_simp
  have key : MvPolynomial.eval₂ φ (fun k => u y k / u y a) νF =
      (u y 0 / u y a) ^ 2 * MvPolynomial.eval₂ φ (u y) μF := by
    rw [← MvPolynomial.coe_eval₂Hom]
    simp only [νF]
    rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_bind₁, hfun,
      MvPolynomial.coe_eval₂Hom]
  change M y * MvPolynomial.eval₂ φ (u y) μF =
    (M y * u y a ^ 2) * MvPolynomial.eval₂ φ (fun k => u y k / u y a) νF
  rw [key]
  simp only [hu0]
  have := hua y
  field_simp

theorem gaussCompletionMoments_lemma2 (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (h : isMomentData K d HH D' u M x 0)
    (μ : MvPolynomial (Fin (d + 1)) (GaussCompletion K d))
    (hμ : ∀ m, μ.coeff m ∈ Set.range (toGaussCompletion K d)) :
    ∃ r : MvRationalFunctionField K d,
      ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ = ratFuncToExtension K d HH r := by
  have hloc := gaussCompletionMoments_lemma6 hK D' u M x h μ hμ
  obtain ⟨s0, hs0, hT0⟩ := hloc 0
  have hall : ∀ a, s0 ∈ adjoinOmittedVarField (K := K) a := fun a => by
    obtain ⟨s, hs, hTs⟩ := hloc a
    have e1 : algebraMap (GaussCompletion K d) HH s0 = algebraMap (GaussCompletion K d) HH s := by
      rw [← hT0, ← hTs]
    have e : s0 = s := (algebraMap (GaussCompletion K d) HH).injective e1
    rw [e]
    exact hs
  obtain ⟨r, hr⟩ := rationalOfSeparatelyRational_var hK s0 (fun j => (mem_adjoinOmittedVarField_iff j s0).mp (hall j))
  refine ⟨r, ?_⟩
  rw [hT0, ← hr, ratFuncToExtension, RingHom.comp_apply]

theorem gaussCompletionMoments_lemma1 (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (h : isMomentData K d HH D' u M x 0) (y : Y) :
    M y ∈ Subfield.closure (Set.range (ratFuncToExtension K d HH) ∪ Set.range (u y)) := by
  classical
  set L := Subfield.closure (Set.range (ratFuncToExtension K d HH) ∪ Set.range (u y)) with hL
  have hιL : ∀ r, ratFuncToExtension K d HH r ∈ L := fun r => Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
  have huL : ∀ j, u y j ∈ L := fun j => Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  have hinj := h.2.1
  have hM0 := h.2.2.2.2.1
  let G : MvPolynomial (Fin (d + 1)) HH :=
    ∏ p ∈ (Finset.univ : Finset (Y × Y)).filter (fun p => p.1 ≠ p.2),
      ∑ j, MvPolynomial.X j * MvPolynomial.C (u p.1 j - u p.2 j)
  have hG : G ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj⟩ : ∃ j, u p.1 j ≠ u p.2 j := by
      by_contra hc
      push Not at hc
      exact hp' (hinj (funext hc))
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
    exact hj (sub_eq_zero.mp (by simpa [Pi.single_apply] using h1))
  obtain ⟨w, hw⟩ := exists_eval_comp_ne_zero_of_infinite (constantsToExtension K d HH) G hG
  set v : Y → HH := fun y' => ∑ j, constantsToExtension K d HH (w j) * u y' j with hv
  have hvinj : Function.Injective v := by
    intro y1 y2 h12
    by_contra hne
    apply hw
    show MvPolynomial.eval _ (∏ p ∈ _, _) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (i := (y1, y2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) ?_
    have e : ∑ j, constantsToExtension K d HH (w j) * (u y1 j - u y2 j) = v y1 - v y2 := by
      simp only [hv, mul_sub, Finset.sum_sub_distrib]
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Function.comp_apply]
    rw [e, h12, sub_self]
  have hs : ∀ n : ℕ, ∑ y', M y' * v y' ^ n ∈ (ratFuncToExtension K d HH).fieldRange := by
    intro n
    let μR : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d) :=
      (∑ j, MvPolynomial.C (algebraMap K _ (w j)) * MvPolynomial.X j) ^ n
    obtain ⟨r, hr⟩ := gaussCompletionMoments_lemma2 hK D' u M x h (MvPolynomial.map (toGaussCompletion K d) μR)
      (fun m => ⟨_, (MvPolynomial.coeff_map _ _ _).symm⟩)
    have e : ∀ y', MvPolynomial.eval₂ (algebraMap _ HH) (u y') (MvPolynomial.map (toGaussCompletion K d) μR)
        = v y' ^ n := by
      intro y'
      rw [MvPolynomial.eval₂_map]
      simp only [μR, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hv]
      rfl
    simp only [e] at hr
    rw [hr]
    exact RingHom.mem_fieldRange_self _ _
  have hP := kronecker_coeff_prod_X_sub_C_mem_of_power_sums_mem (ratFuncToExtension K d HH).fieldRange v hvinj M hM0 hs
  have hvL : v y ∈ L := sum_mem fun j _ => mul_mem (hιL (algebraMap K _ (w j))) (huL j)
  set P := ∏ y', (Polynomial.X - Polynomial.C (v y')) with hPdef
  have hPL : P ∈ Polynomial.lifts L.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp (hP i)
    exact ⟨⟨P.coeff i, by rw [← hr]; exact hιL r⟩, rfl⟩
  obtain ⟨PL, hPL'⟩ := (Polynomial.lifts_iff_set_range _).mp hPL
  have hq : (Polynomial.X - Polynomial.C (⟨v y, hvL⟩ : L)).Monic := Polynomial.monic_X_sub_C _
  set ℓ := (PL /ₘ (Polynomial.X - Polynomial.C (⟨v y, hvL⟩ : L))).map L.subtype with hℓ
  have hℓe : ℓ = ∏ y' ∈ Finset.univ.erase y, (Polynomial.X - Polynomial.C (v y')) := by
    have hqm : (Polynomial.X - Polynomial.C (⟨v y, hvL⟩ : L)).map L.subtype =
        Polynomial.X - Polynomial.C (v y) := by
      simp
    rw [hℓ, Polynomial.map_divByMonic _ hq, hPL', hPdef, hqm,
      ← Finset.mul_prod_erase Finset.univ (fun y' => Polynomial.X - Polynomial.C (v y'))
        (Finset.mem_univ y),
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  have hℓv : ∀ y', y' ≠ y → ℓ.eval (v y') = 0 := by
    intro y' hy'
    rw [hℓe, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy', Finset.mem_univ _⟩) (by simp)
  have hℓy : ℓ.eval (v y) ≠ 0 := by
    rw [hℓe, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun y' hy' => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hy').1 (hvinj e).symm)
  have hℓc : ∀ n, ℓ.coeff n ∈ L := fun n => by
    rw [hℓ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have hsum : ∑ y', M y' * ℓ.eval (v y') = M y * ℓ.eval (v y) :=
    Finset.sum_eq_single y (fun y' _ hy' => by rw [hℓv y' hy', mul_zero])
      (fun hy => absurd (Finset.mem_univ y) hy)
  have hSL : ∑ y', M y' * ℓ.eval (v y') ∈ L := by
    have e : ∑ y', M y' * ℓ.eval (v y') =
        ∑ n ∈ Finset.range (ℓ.natDegree + 1), ℓ.coeff n * ∑ y', M y' * v y' ^ n := by
      simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun y' _ => by ring
    rw [e]
    refine sum_mem fun n _ => mul_mem (hℓc n) ?_
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp (hs n)
    rw [← hr]
    exact hιL r
  have hℓyL : ℓ.eval (v y) ∈ L := by
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (hℓc n) (pow_mem hvL n)
  have e : M y = (∑ y', M y' * ℓ.eval (v y')) / ℓ.eval (v y) := by
    rw [hsum]
    field_simp
  rw [e]
  exact div_mem hSL hℓyL

end
