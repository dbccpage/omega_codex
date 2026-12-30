import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.BoundedDerivationStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Limit

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem kill_poly (E : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (hE : ∀ k, E (X k) = 0) (P : MvPolynomial (Fin g) C') :
    E (P : MvPowerSeries (Fin g) C') = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap, Derivation.map_algebraMap]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, hP, hQ, add_zero]
  | mul_X P k hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, hE, hP, smul_zero, smul_zero, add_zero]

theorem kill_dvd (E : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (hE : ∀ k, E (X k) = 0) (i : Fin g) (N : ℕ) {h : MvPowerSeries (Fin g) C'}
    (hh : (X i : MvPowerSeries (Fin g) C') ^ N ∣ h) (J : Fin g →₀ ℕ) (hJ : J i < N) :
    coeff J (E h) = 0 := by
  obtain ⟨q, rfl⟩ := hh
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) J hJ

theorem mvPowerSeries_derivation_eq_zero_of_X (E : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (hE : ∀ k, E (X k) = 0) (f : MvPowerSeries (Fin g) C') : E f = 0 := by
  classical
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have : f = MvPowerSeries.C (coeff 0 f) := by
      ext I
      have hI : I = 0 := Subsingleton.elim _ _
      subst hI
      simp
    rw [this, MvPowerSeries.c_eq_algebraMap, Derivation.map_algebraMap]
  ext J
  rw [map_zero]
  set N : ℕ := (∑ i, J i) + 1 with hN
  have hJN : ∀ i, J i < N := fun i => by
    rw [hN]; exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => J i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set n : Fin g →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => N) with hn
  have hnv : ∀ i, n i = N := fun i => rfl
  set t := MvPowerSeries.trunc C' n f
  set h := f - (t : MvPowerSeries (Fin g) C')
  have hh : ∀ I, I < n → coeff I h = 0 := by
    intro I hI
    simp [h, t, MvPowerSeries.coeff_trunc, hI]
  let cond : Fin g → (Fin g →₀ ℕ) → Prop := fun i I => N ≤ I i ∧ ∀ j, j < i → I j < N
  let hp : Fin g → MvPowerSeries (Fin g) C' := fun i I => if cond i I then coeff I h else 0
  have hsum : h = ∑ i, hp i := by
    ext I
    rw [map_sum]
    by_cases hex : ∃ i, N ≤ I i
    · let S := Finset.univ.filter fun i => N ≤ I i
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      set i0 := S.min' hS
      have hi0 : cond i0 I := by
        refine ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun j hj => ?_⟩
        by_contra hc; push_neg at hc
        exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)) (not_le.mpr hj)
      rw [Finset.sum_eq_single i0]
      · change coeff I h = (if cond i0 I then coeff I h else 0); rw [if_pos hi0]
      · intro j _ hj
        change (if cond j I then coeff I h else 0) = 0
        rw [if_neg]
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hj with hlt | hlt
        · exact absurd hj1 (not_le.mpr (hi0.2 j hlt))
        · exact absurd hi0.1 (not_le.mpr (hj2 i0 hlt))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · push_neg at hex
      have hlt : I < n := by
        refine lt_of_le_of_ne (fun i => (hex i).le) ?_
        intro heq
        have := hex ⟨0, hg⟩
        rw [heq, hnv] at this
        exact lt_irrefl _ this
      rw [hh I hlt]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      change (if cond i I then coeff I h else 0) = 0
      rw [if_neg]
      exact fun hc => absurd hc.1 (not_le.mpr (hex i))
  have hdvd : ∀ i, (X i : MvPowerSeries (Fin g) C') ^ N ∣ hp i := by
    intro i
    rw [X_pow_dvd_iff]
    intro m hm
    change (if cond i m then coeff m h else 0) = 0
    rw [if_neg]
    exact fun hc => absurd hc.1 (not_le.mpr hm)
  have hf : f = (t : MvPowerSeries (Fin g) C') + ∑ i, hp i := by rw [← hsum]; simp [h]
  rw [hf, map_add, kill_poly E hE, zero_add, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => kill_dvd E hE i N (hdvd i) J (hJN i)

theorem derivationMixedRadiusBound_thm : derivationMixedRadiusBound := by
  intro C' _ _ g r hr d hd ρ hρ s hs hsρ f hf
  classical
  have hρ0 : ∀ i, 0 < ρ i := fun i => (hρ i).1
  have hrr : ∀ _ : Fin g, 0 < r := fun _ => hr
  set D2 : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C') :=
    vectorFieldDerivation (fun k => d (X k)) with hD2
  have hD2v : ∀ f, D2 f = ∑ k, d (X k) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') k f := by
    intro f
    have key : ∀ (S : Finset (Fin g)), (∑ i ∈ S, d (X i) • powerSeriesPartialDeriv (C' := C') i) f =
        ∑ i ∈ S, d (X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') i f := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
          smul_eq_mul]
        rfl
    exact key Finset.univ
  have hE : ∀ k, (d - D2) (X k) = 0 := by
    intro k
    rw [Derivation.coe_sub, Pi.sub_apply, hD2v, sub_eq_zero]
    simp only [MvPowerSeries.pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hkj : k ≠ j := Ne.symm hj
      simp [hkj]
    · simp
  have hdD : ∀ f, d f = D2 f := by
    intro f
    have := mvPowerSeries_derivation_eq_zero_of_X (d - D2) hE f
    rwa [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero] at this
  have hsub : tateAlgebraEqualRadius C' g r ≤ polyradiusTateAlgebra C' g ρ :=
    (tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) ρ hρ0 (fun i => (hρ i).2)).1
  have hXk : ∀ k, d (X k) ∈ polyradiusTateAlgebra C' g ρ ∧ polyradiusGaussNorm ρ (d (X k)) ≤ 1 := by
    intro k
    have hX : (X k : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r := by
      rw [MvPowerSeries.X]; exact MvPowerSeries.isRestricted_monomial _ _ _
    obtain ⟨hm, hb⟩ := hd _ hX
    rw [polyradiusGaussNorm_X hrr, div_self hr.ne'] at hb
    refine ⟨hsub hm, polyradiusGaussNorm_le_of_forall_le zero_le_one fun I => ?_⟩
    have h1 := (norm_coeff_mul_pow_le_polyradiusGaussNorm hm I).trans hb
    have h2 : I.prod (fun i e => ρ i ^ e) ≤ r ^ (Finsupp.degree I) := by
      rw [← prod_pow_eq_pow_degree]
      exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hρ0 i).le _)
        (fun i _ => pow_le_pow_left₀ (hρ0 i).le (hρ i).2 _)
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
  have hpd := tateDerivBound_thm (C' := C') (g := g) ρ hρ0
  have hterm : ∀ k, d (X k) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') k f ∈ polyradiusTateAlgebra C' g ρ ∧
      polyradiusGaussNorm ρ (d (X k) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') k f) ≤ polyradiusGaussNorm ρ f / s := by
    intro k
    obtain ⟨hm1, hb1⟩ := hXk k
    obtain ⟨hm2, hb2⟩ := hpd k f hf
    refine ⟨Subring.mul_mem _ hm1 hm2, ?_⟩
    change polyradiusGaussNorm ρ (d (X k) * powerSeriesPartialDeriv k f) ≤ _
    rw [polyradiusGaussNorm_mul hρ0 hm1 hm2]
    have hg0 : 0 ≤ polyradiusGaussNorm ρ f := polyradiusGaussNorm_nonneg _ _
    calc polyradiusGaussNorm ρ (d (X k)) * polyradiusGaussNorm ρ (powerSeriesPartialDeriv k f) ≤ 1 * (polyradiusGaussNorm ρ f / ρ k) :=
          mul_le_mul hb1 hb2 (polyradiusGaussNorm_nonneg _ _) zero_le_one
      _ ≤ polyradiusGaussNorm ρ f / s := by
          rw [one_mul]; exact div_le_div_of_nonneg_left hg0 hs (hsρ k)
  have hsumb : ∀ (S : Finset (Fin g)), (∑ k ∈ S, d (X k) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') k f) ∈ polyradiusTateAlgebra C' g ρ ∧
      polyradiusGaussNorm ρ (∑ k ∈ S, d (X k) * CompatibilityTheory.MvPowerSeries.pderiv (R := C') k f) ≤ polyradiusGaussNorm ρ f / s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using Subring.zero_mem _, ?_⟩
      rw [Finset.sum_empty]
      have := polyradiusGaussNorm_C ρ (0 : C')
      simp only [map_zero, norm_zero] at this
      rw [this]; exact div_nonneg (polyradiusGaussNorm_nonneg _ _) hs.le
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      refine ⟨Subring.add_mem _ (hterm a).1 ih.1, ?_⟩
      exact (polyradiusGaussNorm_add_le_max hρ0 (hterm a).1 ih.1).trans (max_le (hterm a).2 ih.2)
  rw [hdD, hD2v]
  exact hsumb Finset.univ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
