import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.RegularityWeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Reg
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z Polynomial IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem Rel.of_map {R S : Type} [CommRing R] [CommRing S] {φ : ℤ_[p] →+* R} {ψ : ℤ_[p] →+* S} {f : R →+* S}
    (hf : Function.Injective f) (hψ : ∀ z, f (φ z) = ψ z) {a b : R} (h : Rel ψ (f a) (f b)) : Rel φ a b := by
  obtain ⟨m, c, hm, e⟩ := h
  exact ⟨m, c, hm, hf (by simpa [map_sum, hψ] using e)⟩

theorem rel_one {v : Qp p} (hv : ‖v‖ ≤ 1) : Rel (algebraMap ℤ_[p] (Qp p)) v 1 := by
  have hi : IsIntegral ℚ_[p] v := (Algebra.IsAlgebraic.isAlgebraic v).isIntegral
  set P := minpoly ℚ_[p] v
  have hc : ∀ i, ‖P.coeff i‖ ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hi)).1 (by
    show spectralNorm ℚ_[p] (Qp p) v ≤ 1
    rwa [PadicAlgCl.spectralNorm_eq])
  let cz : ℕ → ℤ_[p] := fun i => ⟨P.coeff i, hc i⟩
  refine ⟨P.natDegree, fun i => -cz i, minpoly.natDegree_pos hi, ?_⟩
  have h := minpoly.aeval ℚ_[p] v
  rw [aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hi).coeff_natDegree, one_smul] at h
  rw [eq_neg_of_add_eq_zero_right h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = algebraMap ℤ_[p] (Qp p) (-cz i) * v ^ i * 1 ^ (P.natDegree - i)
  rw [one_pow, mul_one, map_neg, neg_mul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem norm_prime_eq_inv₇ : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_p]

section Field
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem norm_zpow_unif {ϖ : Qp p} (hϖ : IsUnif E ϖ) {a : Qp p} (ha : a ∈ E) (h0 : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = ‖ϖ‖ ^ n := by
  obtain ⟨hE, h1, h2, h3⟩ := hϖ
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (x := ‖a‖) (y := ‖ϖ‖⁻¹) (norm_pos_iff.2 h0)
    ((one_lt_inv₀ (norm_pos_iff.2 h1)).2 h2)
  refine ⟨-n, ?_⟩
  rw [inv_zpow'] at hn hn'
  refine le_antisymm ?_ hn
  have hp : (0 : ℝ) < ‖ϖ‖ ^ (-(n + 1)) := zpow_pos (norm_pos_iff.2 h1) _
  have := h3 (a * (ϖ ^ (-(n + 1)))⁻¹) (mul_mem ha (inv_mem (zpow_mem hE _))) (by
    rw [norm_mul, norm_inv, norm_zpow, ← div_eq_mul_inv, div_lt_one hp]; exact hn')
  rw [norm_mul, norm_inv, norm_zpow, ← div_eq_mul_inv, div_le_iff₀ hp] at this
  refine this.trans (le_of_eq ?_)
  rw [show -n = 1 + -(n + 1) by ring, zpow_add₀ (norm_ne_zero_iff.2 h1), zpow_one]

theorem mem_of_roots (S : Submodule ℚ_[p] (Qp p)) (hSE : S ≤ E.toSubmodule)
    (hu : ∀ a ∈ E, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : Qp p)‖)
    (hr : ∀ f : ℕ, 0 < f → ∀ ζ ∈ E, ζ ^ p ^ f = ζ → ζ ∈ S) : E.toSubmodule ≤ S := by
  have hp1 : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt
  have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹_›
  have hfin : FiniteDimensional ℚ_[p] S := Submodule.finiteDimensional_of_le hSE
  have hcl : IsClosed (S : Set (Qp p)) := S.closed_of_finiteDimensional
  have step : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ ζ ∈ S, ‖ζ‖ ≤ 1 ∧ ‖x - ζ‖ < 1 := by
    intro x hx hx1
    obtain ⟨m, n, hmn, e⟩ := pigeonE E (fun k => (⟨x, hx, hx1⟩ : OE E) ^ p ^ k) one_pos
    obtain ⟨f, hf, rfl⟩ : ∃ f, 0 < f ∧ n = m + f := ⟨n - m, by omega, by omega⟩
    set O := OE E
    set X₀ : O := ⟨x, hx, hx1⟩
    have hsmall : ‖((X₀ ^ p ^ f - X₀ : O) : Qp p)‖ < 1 := by
      obtain ⟨r, hr⟩ := (Commute.all (X₀ ^ p ^ f - X₀) X₀).exists_add_pow_prime_pow_eq (Fact.out : p.Prime) m
      rw [sub_add_cancel, ← pow_mul, ← pow_add, add_comm f m] at hr
      have e' : ((X₀ ^ p ^ f - X₀) ^ p ^ m : O) = (X₀ ^ p ^ (m + f) - X₀ ^ p ^ m) +
          (p : O) * (-((X₀ ^ p ^ f - X₀) * X₀ * r)) := by rw [hr]; ring
      have hlt : ‖(((X₀ ^ p ^ f - X₀) ^ p ^ m : O) : Qp p)‖ < 1 := by
        rw [e', Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · rw [norm_sub_rev]; exact e
        · rw [norm_mul]
          refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (-((X₀ ^ p ^ f - X₀) * X₀ * r)).2.2) ?_
          simpa using hp1
      rw [Subalgebra.coe_pow, norm_pow] at hlt
      by_contra h
      exact absurd hlt (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
    have hdiv : (p : O) ∣ X₀ ^ p ^ f - X₀ := by
      rw [← pow_one (p : O), p_pow_dvd_integers_iff_norm_le E 1, pow_one, ← npQ]; exact hu _ (X₀ ^ p ^ f - X₀).2.1 hsmall
    have hk : ∀ k : ℕ, ‖((X₀ ^ p ^ (f * (k + 1)) - X₀ ^ p ^ (f * k) : O) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ (k + 1) := by
      intro k
      rw [npQ, ← p_pow_dvd_integers_iff_norm_le E]
      refine (pow_dvd_pow _ (by nlinarith : k + 1 ≤ f * k + 1)).trans ?_
      have := dvd_sub_pow_of_dvd_sub hdiv (f * k)
      rwa [← pow_mul, ← pow_add, show f + f * k = f * (k + 1) by ring] at this
    set y : ℕ → Qp p := fun k => x ^ p ^ (f * k)
    have hy : ∀ k, ‖y (k + 1) - y k‖ ≤ ‖(p : Qp p)‖ ^ (k + 1) := fun k => by simpa [y, X₀] using hk k
    have hall : ∀ k, ‖y k - x‖ ≤ ‖(p : Qp p)‖ := by
      intro k
      induction k with
      | zero => simp [y]
      | succ k ih =>
        rw [show y (k + 1) - x = (y (k + 1) - y k) + (y k - x) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hy k).trans
          (pow_le_of_le_one (norm_nonneg _) hp1.le (by omega))) ih)
    have hc : CauchySeq y := cauchySeq_of_le_geometric _ ‖(p : Qp p)‖ hp1 fun k => by
      rw [dist_eq_norm, norm_sub_rev, ← pow_succ']; exact hy k
    obtain ⟨ζ, hζE, hζ⟩ := cauchySeq_tendsto_of_isComplete E.toSubmodule.complete_of_finiteDimensional
      (fun k => (pow_mem hx _ : x ^ p ^ (f * k) ∈ E)) hc
    refine ⟨ζ, hr f hf ζ hζE ?_, le_of_tendsto' hζ.norm fun k => ?_, ?_⟩
    · refine tendsto_nhds_unique (hζ.pow (p ^ f)) ?_
      have : (fun k => y k ^ p ^ f) = fun k => y (k + 1) := funext fun k => by
        simp only [y, ← pow_mul, ← pow_add, mul_add, mul_one]
      rw [this]; exact hζ.comp (Filter.tendsto_add_atTop_nat 1)
    · simpa [y] using pow_le_one₀ (norm_nonneg _) hx1
    · refine lt_of_le_of_lt (le_of_tendsto' ((tendsto_const_nhds (x := x)).sub hζ).norm fun k => ?_) hp1
      rw [norm_sub_rev]; exact hall k
  have hp0 : (p : Qp p) ≠ 0 := by rw [← norm_pos_iff, npQ]; exact norm_p_padicComplex_pos
  have hpS : ∀ (n : ℕ) {z : Qp p}, z ∈ S → (p : Qp p) ^ n * z ∈ S := fun n z hz => by
    have := S.smul_mem ((p : ℚ_[p]) ^ n) hz
    rwa [Algebra.smul_def, map_pow, map_natCast] at this
  have approx : ∀ x ∈ E, ‖x‖ ≤ 1 → ∀ n : ℕ, ∃ s ∈ S, ‖x - s‖ ≤ ‖(p : Qp p)‖ ^ n := by
    intro x hx hx1 n
    induction n with
    | zero => exact ⟨0, S.zero_mem, by simpa using hx1⟩
    | succ n ih =>
      obtain ⟨s, hs, hsn⟩ := ih
      set z := (x - s) / (p : Qp p) ^ n
      have hz : z ∈ E := div_mem (sub_mem hx (hSE hs)) (pow_mem (IntermediateField.natCast_mem E p) _)
      have hz1 : ‖z‖ ≤ 1 := by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hsn (by positivity)
      obtain ⟨ζ, hζ, -, hlt⟩ := step z hz hz1
      refine ⟨s + (p : Qp p) ^ n * ζ, S.add_mem hs (hpS n hζ), ?_⟩
      rw [show x - (s + (p : Qp p) ^ n * ζ) = (p : Qp p) ^ n * (z - ζ) by
        simp only [z]; field_simp; ring, norm_mul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left (hu _ (sub_mem hz (hSE hζ)) hlt) (by positivity)
  intro x hx
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖(p : Qp p)‖ ^ N * ‖x‖ ≤ 1 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (‖x‖ + 1)⁻¹ by positivity) hp1
    refine ⟨N, (mul_le_mul hN.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity)).trans ?_⟩
    rw [inv_mul_cancel₀ (by positivity)]
  have h1 : (p : Qp p) ^ N * x ∈ S := by
    choose s hs hsn using approx _ (mul_mem (pow_mem (IntermediateField.natCast_mem E p) N) hx) (by rwa [norm_mul, norm_pow])
    refine hcl.mem_of_tendsto (b := Filter.atTop) (f := s) (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (Filter.Eventually.of_forall hs)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev _ _).trans_le (hsn n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1)
  have h2 := S.smul_mem ((p : ℚ_[p]) ^ N)⁻¹ h1
  rwa [Algebra.smul_def, map_inv₀, map_pow, map_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul] at h2
end Field

theorem eq_of_mA_tm_eq {f : ℕ} (hf : 0 < f) {y y' : Fl p} (hy : y ^ p ^ f = y) (hy' : y' ^ p ^ f = y')
    (h : mA p (tm y) = mA p (tm y')) : y = y' := by
  have hyy : (y - y') ^ p ^ f = y - y' := by
    apply IsFractionRing.injective (Fl p) (Cfl p)
    rw [map_pow, map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, hy, hy']
  have hm : pb p ∣ y - y' := by
    have := (mem_J _).1 (by simpa using mem_J0_pow_of_prime_pow_dvd_mA (p := p) (k := 1) (x := tm y - tm y') (by
      rw [map_sub, h, sub_self]; exact dvd_zero _))
    rwa [map_sub, coeffZero_teichmuller, coeffZero_teichmuller] at this
  by_contra hne
  have h1 : (y - y') ^ (p ^ f - 1) * (y - y') = 1 * (y - y') := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), hyy, one_mul]
  have hu : IsUnit (y - y') := (isUnit_pow_iff (by
    have := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
    omega)).1 ((mul_right_cancel₀ (sub_ne_zero.2 hne) h1) ▸ isUnit_one)
  have hpb := isUnit_of_dvd_unit hm hu
  rw [integerTilt_isUnit_iff_tiltNorm_eq_one, tiltNorm_pFlat₄] at hpb
  exact absurd hpb norm_p_lt.ne

theorem card_roots_eq_natDegree_of_monic : ∀ (n : ℕ) (P : (Fl p)[X]), P.Monic → P.natDegree = n → P.roots.card = n := by
  intro n
  induction n with
  | zero => intro P hP h; rw [hP.natDegree_eq_zero.1 h, roots_one]; rfl
  | succ n ih =>
    intro P hP h
    obtain ⟨r, hr⟩ := tilt_exists_isRoot_of_monic P hP (by omega)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hr
    have hQ : Q.Monic := (monic_X_sub_C r).of_mul_monic_left hP
    rw [natDegree_mul (X_sub_C_ne_zero r) hQ.ne_zero, natDegree_X_sub_C] at h
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hQ.ne_zero), Multiset.card_add, roots_X_sub_C,
      ih Q hQ (by omega), Multiset.card_singleton, add_comm]

variable (p) in
abbrev PeriodRingFractionField : Type := FractionRing (BmaxPlusWithCoefficients p ℤ_[p])
variable (p) in
abbrev jM : AmaxWithCoefficients p ℤ_[p] →+* PeriodRingFractionField p := (algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p)).comp (mB p ℤ_[p])
variable (p) in
abbrev padicIntToPeriodFraction : ℤ_[p] →+* PeriodRingFractionField p := (algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p)).comp (zB p ℤ_[p])
theorem jM_injective₂ : Function.Injective (jM p) := (IsFractionRing.injective (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p)).comp mB_injective
theorem zB_injective : Function.Injective (zB p ℤ_[p]) := fun a b h => by
  have e := congrArg ιp h
  rw [ιp_z, ιp_z] at e
  have h1 : algebraMap ℤ_[p] (Qp p) a = algebraMap ℤ_[p] (Qp p) b := (fD p).injective e
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)] at h1
  exact IsFractionRing.injective ℤ_[p] ℚ_[p] ((algebraMap ℚ_[p] (Qp p)).injective h1)
theorem rB_comp_aR : (rB p ℤ_[p]).comp (aR p ℤ_[p]) = zB p ℤ_[p] := by ext z; simp [zB, ← aR_alg]
theorem jM_zm_eq_jZ (z : ℤ_[p]) : jM p (zm p z) = padicIntToPeriodFraction p z := rfl

theorem frac_M (v : PeriodRingFractionField p) : ∃ A B : AmaxWithCoefficients p ℤ_[p], B ≠ 0 ∧ v * jM p B = jM p A := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (BmaxPlusWithCoefficients p ℤ_[p])) v
  obtain ⟨⟨A, s⟩, eA⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) a
  obtain ⟨⟨B, t⟩, eB⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) b
  have eA' : a * mB p ℤ_[p] s = mB p ℤ_[p] A := eA
  have eB' : b * mB p ℤ_[p] t = mB p ℤ_[p] B := eB
  have hs : ∀ u : Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]), IsUnit (mB p ℤ_[p] u) := fun u =>
    IsLocalization.map_units (BmaxPlusWithCoefficients p ℤ_[p]) u
  refine ⟨A * t, B * s, fun h => ?_, ?_⟩
  · have := congrArg (mB p ℤ_[p]) h
    rw [map_mul, ← eB', map_zero] at this
    exact mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hb) (hs t).ne_zero) (hs s).ne_zero this
  · simp only [RingHom.comp_apply, map_mul, ← eA', ← eB']
    linear_combination (algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p) (mB p ℤ_[p] s) *
      algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p) (mB p ℤ_[p] t)) * e

end ArtinAllFieldsProofs.UnipotentResidualBasis.Reg

namespace ArtinAllFieldsProofs.UnipotentResidualBasis
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z Polynomial Reg IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem alg_dvd (a b : BmaxPlusWithCoefficients p ℤ_[p]) (hb : b ≠ 0) (P : ℤ_[p][X]) (hP : P ≠ 0)
    (h : ∑ i ∈ Finset.range (P.natDegree + 1),
      rB p ℤ_[p] (aR p ℤ_[p] (P.coeff i)) * a ^ i * b ^ (P.natDegree - i) = 0) : b ∣ a := by
  classical
  set j := algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (PeriodRingFractionField p)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hzF : Function.Injective (padicIntToPeriodFraction p) := hj.comp zB_injective
  let φq : ℚ_[p] →+* PeriodRingFractionField p := IsFractionRing.lift hzF
  let : Algebra ℚ_[p] (PeriodRingFractionField p) := φq.toAlgebra
  have hz : ∀ z, algebraMap ℚ_[p] (PeriodRingFractionField p) (algebraMap ℤ_[p] ℚ_[p] z) = padicIntToPeriodFraction p z := fun z =>
    IsFractionRing.lift_algebraMap hzF z
  have hjb : j b ≠ 0 := (map_ne_zero_iff j hj).2 hb
  set x : PeriodRingFractionField p := j a / j b
  have hx : IsIntegral ℚ_[p] x := by
    refine IsAlgebraic.isIntegral ⟨P.map (algebraMap ℤ_[p] ℚ_[p]),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 hP, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_eq_sum_range]
    have h0 := congrArg j h
    rw [map_sum, map_zero] at h0
    refine ((mul_eq_zero (a := j b ^ P.natDegree)).1 ?_).resolve_left (pow_ne_zero _ hjb)
    rw [Finset.mul_sum, ← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [RingHom.comp_apply, hz, map_mul, map_mul, map_pow, map_pow, div_pow,
      ← Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi), pow_add, Nat.add_sub_cancel,
      show rB p ℤ_[p] (aR p ℤ_[p] (P.coeff i)) = zB p ℤ_[p] (P.coeff i) from RingHom.congr_fun rB_comp_aR _]
    simp only [padicIntToPeriodFraction, RingHom.comp_apply]
    field_simp
    exact mul_comm _ _
  set L := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] L := adjoin.finiteDimensional hx
  let σ : L →ₐ[ℚ_[p]] Qp p := @IsAlgClosed.lift _ _ _ _ _ _ _ _ _ _ _
    DivisionSemiring.to_moduleIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree (Algebra.IsAlgebraic.of_finite _ _)
  set E : PadicCoeffField p := σ.fieldRange
  have : FiniteDimensional ℚ_[p] E := LinearMap.finiteDimensional_range σ.toLinearMap
  have hint : ∀ (u : L) (A B : AmaxWithCoefficients p ℤ_[p]), (u : PeriodRingFractionField p) * jM p B = jM p A → ‖σ u‖ ≤ 1 → Rel (zm p) A B := by
    intro u A B hAB hu
    let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
    have hσ : ∀ z, σ.toRingHom (ψ z) = algebraMap ℤ_[p] (Qp p) z := fun z =>
      (σ.commutes _).trans (IsScalarTower.algebraMap_apply _ _ _ _).symm
    have h1 : Rel ψ u 1 := Rel.of_map σ.toRingHom.injective hσ (by rw [map_one]; exact rel_one hu)
    have h2 := ((h1.map L.val.toRingHom).smul (jM p B))
    rw [map_one, mul_one] at h2
    rw [show jM p B * L.val.toRingHom u = jM p A by rw [← hAB, mul_comm]; rfl] at h2
    refine Rel.of_map jM_injective₂ (fun z => ?_) h2
    exact (jM_zm_eq_jZ z).trans ((hz z).symm.trans rfl)
  obtain ⟨ϖ, hϖ⟩ := ex_unif E
  have hpQ : (p : Qp p) ≠ 0 := by rw [← norm_pos_iff, npQ]; exact norm_p_padicComplex_pos
  have hp1 : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt
  obtain ⟨e, he⟩ := norm_zpow_unif E hϖ (IntermediateField.natCast_mem E p) hpQ
  have hu : ∀ y ∈ E, ‖y‖ < 1 → ‖y‖ ≤ ‖(p : Qp p)‖ := by
    suffices e = 1 by intro y hy hy'; rw [he, this, zpow_one]; exact hϖ.2.2.2 y hy hy'
    obtain ⟨π, hπ⟩ : ∃ π : L, σ π = ϖ := hϖ.1
    have hπ0 : π ≠ 0 := fun h0 => hϖ.2.1 (by rw [← hπ, h0, map_zero])
    have he0 : 0 < e := by
      by_contra hc; push Not at hc
      have := one_le_zpow_of_nonpos₀ (norm_pos_iff.2 hϖ.2.1) hϖ.2.2.1.le hc
      rw [← he] at this; linarith
    obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le he0.le
    obtain ⟨A, B, hB, hAB⟩ := frac_M (π : PeriodRingFractionField p)
    have hjB : jM p B ≠ 0 := (map_ne_zero_iff _ jM_injective₂).2 hB
    have hA : A ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hAB
      exact (mul_ne_zero (fun hh => hπ0 (Subtype.ext hh)) hjB) hAB
    have hpL : (p : L) ≠ 0 := fun hh => hpQ (by simpa using congrArg σ hh)
    have hnorm : ‖σ (π ^ D / (p : L))‖ = 1 := by
      rw [map_div₀, map_pow, map_natCast, hπ, norm_div, norm_pow, he, zpow_natCast, div_self]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 hϖ.2.1)
    have hpF : (p : PeriodRingFractionField p) ≠ 0 := fun hh => hpL (Subtype.ext (by simpa using hh))
    have hpow : (π : PeriodRingFractionField p) ^ D * jM p B ^ D = jM p A ^ D := by rw [← mul_pow, hAB]
    have r1 : Rel (zm p) (A ^ D) (p * B ^ D) := hint (π ^ D / (p : L)) _ _ (by
      rw [map_mul, map_pow, map_pow, map_natCast, ← hpow]; push_cast; field_simp) hnorm.le
    have r2 : Rel (zm p) (p * B ^ D) (A ^ D) := hint (π ^ D / (p : L))⁻¹ _ _ (by
      rw [map_mul, map_pow, map_pow, map_natCast, ← hpow]; push_cast
      have : (π : PeriodRingFractionField p) ≠ 0 := fun hh => hπ0 (Subtype.ext hh)
      field_simp) (by rw [map_inv₀, norm_inv, hnorm, inv_one])
    obtain ⟨ya, hya⟩ := W_ex hA
    obtain ⟨yb, hyb⟩ := W_ex hB
    have hbal := balanced r1 r2 (hya.pow D) (W_p.mul (hyb.pow D))
    have h1 : (D : ℤ) * (yb - ya) = 1 := by linear_combination -hbal
    exact Int.eq_one_of_mul_eq_one_right he0.le h1
  let V : Submodule ℚ_[p] L :=
    { carrier := {u | (u : PeriodRingFractionField p) ∈ j.range}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {u v} ⟨a', ha'⟩ ⟨b', hb'⟩ => ⟨a' + b', by rw [map_add, ha', hb']; rfl⟩
      smul_mem' := fun c u hu => by
        obtain ⟨w, hw⟩ := hu
        obtain ⟨⟨z, ⟨s, hs⟩⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) c
        have hsu : IsUnit (zB p ℤ_[p] s) := by
          obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : ℤ_[p]ˣ), s = u * (p : ℤ_[p]) ^ k :=
            ⟨_, _, PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero hs)⟩
          rw [map_mul, map_pow, map_natCast, ← map_natCast (mB p ℤ_[p])]
          exact ((u.isUnit).map _).mul ((IsLocalization.map_units (BmaxPlusWithCoefficients p ℤ_[p])
            (⟨(p : AmaxWithCoefficients p ℤ_[p]), 1, pow_one _⟩ : Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))).pow k)
        refine ⟨zB p ℤ_[p] z * ↑hsu.unit⁻¹ * w, ?_⟩
        show _ = ((c • u : L) : PeriodRingFractionField p)
        rw [show ((c • u : L) : PeriodRingFractionField p) = algebraMap ℚ_[p] (PeriodRingFractionField p) c * u from Algebra.smul_def c (u : PeriodRingFractionField p),
          map_mul, map_mul, hw]
        congr 1
        have hc' := congrArg (algebraMap ℚ_[p] (PeriodRingFractionField p)) hc
        rw [map_mul, hz, hz] at hc'
        rw [← mul_left_inj' ((hsu.map j).ne_zero)]
        show _ = _ * padicIntToPeriodFraction p s
        rw [hc', mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one]
        rfl }
  have hroots : ∀ f : ℕ, 0 < f → ∀ ζ : L, ζ ^ p ^ f = ζ → ζ ∈ V := by
    intro f hf ζ hζ
    have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
    set R : (Fl p)[X] := X ^ p ^ f - X
    have hR : R.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
    have hdeg : R.natDegree = p ^ f := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow]
    have hpC : ((p ^ f : ℕ) : Fl p) = 0 := IsFractionRing.injective (Fl p) (Cfl p) (by
      rw [map_natCast, map_zero, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hf.ne'])
    have hnd : R.roots.Nodup := nodup_roots (by
      rw [separable_def, show derivative R = -1 by
        rw [derivative_sub, derivative_X_pow, derivative_X, hpC, map_zero, zero_mul, zero_sub]]
      exact isCoprime_one_right.neg_right)
    set g : Fl p → PeriodRingFractionField p := fun y => jM p (mA p (tm y))
    have hmem : ∀ y ∈ R.roots, y ^ p ^ f = y := fun y hy => by
      simpa [R, sub_eq_zero] using (mem_roots'.1 hy).2
    have hnd' : (R.roots.map g).Nodup := hnd.map_on fun y hy y' hy' e =>
      eq_of_mA_tm_eq hf (hmem y hy) (hmem y' hy') (jM_injective₂ e)
    set R' : (PeriodRingFractionField p)[X] := X ^ p ^ f - X
    have hR' : R' ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (PeriodRingFractionField p) hq
    have hle : R.roots.map g ≤ R'.roots := (Multiset.le_iff_subset hnd').2 fun z hz' => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz'
      rw [mem_roots hR']
      simp only [R', IsRoot, eval_sub, eval_pow, eval_X, g, ← map_pow, hmem y hy, sub_self]
    have heq := Multiset.eq_of_le_of_card_le hle (by
      rw [Multiset.card_map, card_roots_eq_natDegree_of_monic _ R hR hdeg]
      exact (card_roots' R').trans (FiniteField.X_pow_card_sub_X_natDegree_eq (PeriodRingFractionField p) hq).le)
    have hzr : (ζ : PeriodRingFractionField p) ∈ R'.roots := by
      rw [mem_roots hR']
      simp only [R', IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact_mod_cast congrArg Subtype.val hζ
    rw [← heq] at hzr
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 hzr
    exact ⟨mB p ℤ_[p] (mA p (tm y)), hy⟩
  have hall : E.toSubmodule ≤ V.map σ.toLinearMap := mem_of_roots E (V.map σ.toLinearMap)
    (by rintro _ ⟨u, -, rfl⟩; exact ⟨u, rfl⟩) hu (by
      rintro f hf _ ⟨u, rfl⟩ hz'
      refine ⟨u, hroots f hf u (σ.toRingHom.injective ?_), rfl⟩
      simpa using hz')
  obtain ⟨u, hu', hue⟩ := hall (show σ ⟨x, mem_adjoin_simple_self ℚ_[p] x⟩ ∈ E from ⟨_, rfl⟩)
  obtain rfl : u = ⟨x, mem_adjoin_simple_self ℚ_[p] x⟩ := σ.toRingHom.injective hue
  obtain ⟨c, hc⟩ := hu'
  refine ⟨c, hj ?_⟩
  rw [map_mul, hc, mul_div_cancel₀ _ hjb]

end ArtinAllFieldsProofs.UnipotentResidualBasis
