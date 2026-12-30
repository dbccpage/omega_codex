import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Moments
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.KroneckerCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Interpolation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.RationalityCriterion

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]

theorem coeff_prod_linear_form_mem_adjoinOmittedVarField (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1)) (h : isMomentData K d HH D' u M x a)
    (m : Fin (d + 1) →₀ ℕ) :
    (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) :
        MvPolynomial (Fin (d + 1)) HH).coeff m ∈
      (adjoinOmittedVarField (K := K) a).map (algebraMap (GaussCompletion K d) HH) := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hD', hinj, hua, hne, hM0, hperm, hM, hdu, hx, hAb⟩ := h
  set F : Subfield HH := (adjoinOmittedVarField (K := K) a).map (algebraMap (GaussCompletion K d) HH) with hF
  have hmemF : ∀ t ∈ adjoinOmittedVarField (K := K) a, algebraMap (GaussCompletion K d) HH t ∈ F :=
    fun t ht => Subfield.mem_map.mpr ⟨t, ht, rfl⟩
  have hκF : ∀ c : K, constantsToExtension K d HH c ∈ F := fun c =>
    hmemF _ (rationalFunction_mem_adjoinOmittedVarField a (algebraMap K (MvRationalFunctionField K d) c))
  set lf : Y → MvPolynomial (Fin (d + 1)) HH :=
    fun y => ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) with hlf
  have hlf_eval : ∀ (z : Fin (d + 1) → HH) y, MvPolynomial.eval z (lf y) = ∑ j, z j * u y j := by
    intro z y
    simp [hlf, map_sum]
  set G : MvPolynomial (Fin (d + 1)) HH :=
    ∏ p ∈ (Finset.univ : Finset (Y × Y)).filter (fun p => p.1 ≠ p.2), (lf p.1 - lf p.2) with hG'
  have hG : G ≠ 0 := by
    rw [hG', Finset.prod_ne_zero_iff]
    intro p hp h0
    have hne' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    apply hne'
    apply hinj
    funext j
    have := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
    rw [map_sub, hlf_eval, hlf_eval, map_zero] at this
    simpa [Pi.single_apply, sub_eq_zero] using this
  have key : ∀ w : Fin (d + 1) → K, MvPolynomial.eval (constantsToExtension K d HH ∘ w) G ≠ 0 →
      MvPolynomial.eval (constantsToExtension K d HH ∘ w) (∏ y, lf y) ∈ F := by
    intro w hw
    set v : Y → HH := fun y => ∑ j, constantsToExtension K d HH (w j) * u y j with hv
    have hvinj : Function.Injective v := by
      intro y y' hyy
      by_contra hne'
      apply hw
      rw [hG', map_prod]
      apply Finset.prod_eq_zero (i := (y, y'))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      rw [map_sub, hlf_eval, hlf_eval]
      exact sub_eq_zero.mpr hyy
    have hs : ∀ n : ℕ, ∑ y, M y * v y ^ n ∈ F := by
      intro n
      have hmem : ∀ j, gaussCompletionConst K d (w j) ∈ adjoinOmittedVarField (K := K) a := fun j => rationalFunction_mem_adjoinOmittedVarField a _
      set p' : MvPolynomial (Fin (d + 1)) (adjoinOmittedVarField (K := K) a) :=
        (∑ j, MvPolynomial.C ⟨_, hmem j⟩ * MvPolynomial.X j) ^ n with hp'
      have hp : (∑ j, MvPolynomial.C (gaussCompletionConst K d (w j)) * MvPolynomial.X j) ^ n =
          MvPolynomial.map (adjoinOmittedVarField (K := K) a).subtype p' := by
        simp [hp', map_sum, map_pow]
      obtain ⟨t, ht, hteq⟩ := moment_mem_adjoinOmittedVarField_of_coeff_mem hK D' u M x a
        ⟨hD', hinj, hua, hne, hM0, hperm, hM, hdu, hx, hAb⟩
        ((∑ j, MvPolynomial.C (gaussCompletionConst K d (w j)) * MvPolynomial.X j) ^ n)
        (fun m => by rw [hp, CompatibilityTheory.MvPolynomial.coeff_map]; exact (p'.coeff m).2)
      have : ∑ y, M y * v y ^ n = ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y)
          ((∑ j, MvPolynomial.C (gaussCompletionConst K d (w j)) * MvPolynomial.X j) ^ n) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [hv, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sum, constantsToExtension]
      rw [this, hteq]
      exact hmemF t ht
    have hk := kronecker_coeff_prod_X_sub_C_mem_of_power_sums_mem F v hvinj M hM0 hs 0
    have h0 : (∏ y, (Polynomial.X - Polynomial.C (v y))).coeff 0 = ∏ y, (- v y) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp
    rw [h0] at hk
    have he : MvPolynomial.eval (constantsToExtension K d HH ∘ w) (∏ y, lf y) = ∏ y, v y := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [hlf_eval]
      rfl
    have hpn : ∏ y, v y = (-1) ^ (Finset.univ : Finset Y).card * ∏ y, (- v y) := by
      rw [Finset.prod_neg, ← mul_assoc, ← mul_pow]
      simp
    rw [he, hpn]
    exact F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) hk
  exact coeff_mem_subfield_of_eval_mem_off_zero_set F (constantsToExtension K d HH) hκF (∏ y, lf y) G hG key m

theorem exists_rationalFunction_eq_coeff_prod_linear_forms (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (h : isMomentData K d HH D' u M x 0) (m : Fin (d + 1) →₀ ℕ) :
    ∃ r : MvRationalFunctionField K d, (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) :
        MvPolynomial (Fin (d + 1)) HH).coeff m = ratFuncToExtension K d HH r := by
  classical
  have hu0 : ∀ y, u y 0 = 1 := h.2.2.1
  have hne : ∀ y j, u y j ≠ 0 := h.2.2.2.1
  set Φ : MvPolynomial (Fin (d + 1)) HH :=
    ∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) with hΦ
  have hall : ∀ a : Fin (d + 1),
      Φ.coeff m ∈ (adjoinOmittedVarField (K := K) a).map (algebraMap (GaussCompletion K d) HH) := by
    intro a
    have ha := momentData_normalise_coordinate D' u M x h a
    set F := (adjoinOmittedVarField (K := K) a).map (algebraMap (GaussCompletion K d) HH) with hF
    have hΦa : ∀ m', (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j / u y a) :
        MvPolynomial (Fin (d + 1)) HH).coeff m' ∈ F :=
      fun m' => coeff_prod_linear_form_mem_adjoinOmittedVarField hK D' _ _ x a ha m'
    have hy : ∀ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) =
        MvPolynomial.C (u y a) * ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j / u y a) := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← MvPolynomial.C_mul, mul_div_cancel₀ _ (hne y a)]
    have hrel : Φ = MvPolynomial.C (∏ y, u y a) *
        ∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j / u y a) := by
      rw [hΦ, Finset.prod_congr rfl (fun y _ => hy y), Finset.prod_mul_distrib, ← map_prod]
    have hpt : ∀ i, (Pi.single 0 1 : Fin (d + 1) → HH) i ∈ F := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [F.one_mem]
      · simp [hi, F.zero_mem]
    have hevmem : ∀ p : MvPolynomial (Fin (d + 1)) HH, (∀ m', p.coeff m' ∈ F) →
        MvPolynomial.eval (Pi.single 0 1) p ∈ F := by
      intro p hp
      rw [CompatibilityTheory.MvPolynomial.eval_eq]
      exact F.sum_mem fun m' _ => F.mul_mem (hp m') (F.prod_mem fun i _ => F.pow_mem (hpt i) _)
    have hev : MvPolynomial.eval (Pi.single 0 1)
        (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j / u y a) :
          MvPolynomial (Fin (d + 1)) HH) = ∏ y, (u y a)⁻¹ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun y _ => ?_
      simp [map_sum, Pi.single_apply, hu0 y]
    have hprod : ∏ y, u y a ∈ F := by
      have hmem := hevmem _ hΦa
      rw [hev, Finset.prod_inv_distrib] at hmem
      simpa using F.inv_mem hmem
    rw [hrel, CompatibilityTheory.MvPolynomial.coeff_C_mul]
    exact F.mul_mem hprod (hΦa m)
  obtain ⟨c, hc0, hc⟩ := Subfield.mem_map.mp (hall 0)
  have hcF : ∀ a, c ∈ adjoinOmittedVarField (K := K) a := by
    intro a
    obtain ⟨c', hc', hc'e⟩ := Subfield.mem_map.mp (hall a)
    have : c' = c := (algebraMap _ HH).injective (hc'e.trans hc.symm)
    rw [← this]
    exact hc'
  obtain ⟨r, hr⟩ := rationalOfSeparatelyRational_var hK c (fun j => (mem_adjoinOmittedVarField_iff j c).mp (hcF j))
  refine ⟨r, ?_⟩
  rw [← hc, ← hr]
  rfl

end
