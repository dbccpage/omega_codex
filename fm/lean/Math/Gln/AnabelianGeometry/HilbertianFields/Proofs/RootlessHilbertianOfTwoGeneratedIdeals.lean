import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter Topology

theorem TwoGeneratedIdeals.constant_coeff_mem_span_pair (regular_pair_quasi_regular : HilbertianFields.RegularPairQuasiRegular) {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (a b z : R)
    (P : R[X][X]) (a0 : a ≠ 0) (b0 : b ≠ 0) (reg : ∀ z, a ∣ z * b → a ∣ z)
    (h : (P.map (mapRingHom (algebraMap R K))).evalEval (algebraMap R K a / algebraMap R K b) (algebraMap R K (b * z)) = 0) (j : ℕ) :
    (P.coeff 0).coeff j ∈ Ideal.span {a, b} := by
  have ia := IsFractionRing.injective R K
  have b1 : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ ia).2 b0
  rw [evalEval, ← map_C, map_mapRingHom_eval_map, eval_map, eval₂_eq_sum_range] at h
  have d : C b ∣ P.eval (C (b * z)) - P.coeff 0 := by
    have := sub_dvd_eval_sub (C (b * z)) 0 P
    rw [sub_zero, ← coeff_zero_eq_eval_zero] at this
    exact (_root_.map_dvd C (Dvd.intro z rfl)).trans this
  generalize P.eval (C (b * z)) = q at h d
  have s : ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * a ^ i * b ^ (q.natDegree - i) = 0 := by
    apply ia
    rw [map_zero, ← zero_mul (algebraMap R K b ^ q.natDegree), ← h, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [e, Nat.add_sub_cancel_left, map_mul, map_mul, map_pow, map_pow, pow_add, div_pow]
    field_simp
  have m : q.coeff j ∈ Ideal.span {a, b} := by
    by_cases l : j ≤ q.natDegree
    · exact regular_pair_quasi_regular R a b _ _ a0 reg s j l
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 l)]; exact zero_mem _
  have m' : (q - P.coeff 0).coeff j ∈ Ideal.span {a, b} :=
    Ideal.mem_of_dvd _ ((C_dvd_iff_dvd_coeff _ _).1 d j) (Ideal.subset_span (by simp))
  have := sub_mem m m'
  rwa [coeff_sub, sub_sub_cancel] at this

theorem rootlessHilbertianOfTwoGeneratedIdeals_of_liouvilleBound (rootlessHilbertianOfLiouvilleBound_of_valuationRings : HilbertianFields.RootlessHilbertianOfLiouvilleBound) (den : HilbertianFields.RootSpanCommonDenominator) (eqn : HilbertianFields.EquationWithNonzeroConstantTerm) (regular_pair_quasi_regular : HilbertianFields.RegularPairQuasiRegular) (exv : HilbertianFields.AbsoluteValueExtendsToFractionField) : HilbertianFields.RootlessHilbertianOfTwoGeneratedIdeals := by
  intro R R₁ K J _ _ _ _ _ _ _ _ _ ι v x hι x0 vx dv hc
  have : IsDomain R := hι.isDomain ι
  have i₀ : J := Classical.arbitrary J
  obtain ⟨K₁, _, _, _⟩ : ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra R₁ K₁), IsFractionRing R₁ K₁ := ⟨FractionRing R₁, _, _, inferInstance⟩
  have ia := IsFractionRing.injective R K
  have ia₁ := IsFractionRing.injective R₁ K₁
  obtain ⟨φ, hφ⟩ : ∃ φ : K →+* K₁, ∀ r, φ (algebraMap R K r) = algebraMap R₁ K₁ (ι r) :=
    ⟨IsFractionRing.lift (g := (algebraMap R₁ K₁).comp ι) (ia₁.comp hι), fun r => IsFractionRing.lift_algebraMap _ r⟩
  choose w hw using fun i => exv R₁ K₁ (v i)
  obtain ⟨I, e, y, U, hy, hU⟩ : ∃ (I : Type) (e : I → ℕ) (y : I → R) (U : Ultrafilter I), (∀ j i, v i (ι (y j)) = 1) ∧
      ∀ c, c ≠ 0 → ∀ᶠ j in U, ι c ∉ Ideal.span {ι x ^ e j, ι (y j)} := by
    let I := {p : ℕ × R // ∀ i, v i (ι p.2) = 1}
    let S : {c : R // c ≠ 0} → Set I := fun c => {j | ι c ∉ Ideal.span {ι x ^ j.1.1, ι j.1.2}}
    have ne : ∀ c, (S c).Nonempty := fun c => by
      obtain ⟨e, y, h1, h2⟩ := hc c c.2
      exact ⟨⟨(e, y), h1⟩, h2⟩
    have : Nonempty I := ⟨(ne ⟨1, one_ne_zero⟩).some⟩
    have nb : (⨅ c, 𝓟 (S c)).NeBot := iInf_neBot_of_directed (fun c c' => ⟨⟨c * c', mul_ne_zero c.2 c'.2⟩,
      principal_mono.2 fun j h m => h (by rw [map_mul]; exact Ideal.mul_mem_right _ _ m),
      principal_mono.2 fun j h m => h (by rw [map_mul]; exact Ideal.mul_mem_left _ _ m)⟩) fun c => principal_neBot_iff.2 (ne c)
    exact ⟨I, fun j => j.1.1, fun j => j.1.2, Ultrafilter.of (⨅ c, 𝓟 (S c)), fun j => j.2,
      fun c h => Ultrafilter.of_le _ (mem_iInf_of_mem ⟨c, h⟩ (mem_principal_self _))⟩
  have te : Tendsto e U atTop := tendsto_atTop.2 fun k => (hU (x ^ k) (pow_ne_zero _ x0)).mono fun j h => by
    by_contra l
    apply h
    rw [map_pow]
    exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (not_le.1 l).le) (Ideal.subset_span (by simp))
  have ta : ∀ i, Tendsto (fun j => v i (ι x) ^ e j) U (𝓝 0) := fun i =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one ((v i).nonneg _) (vx i)).comp te
  have y0 : ∀ j, ι (y j) ≠ 0 := fun j z => by
    have := hy j i₀
    rw [z, map_zero] at this
    exact zero_ne_one this
  have y1 : ∀ j, algebraMap R K (y j) ≠ 0 := fun j => (map_ne_zero_iff _ ia).2 fun z => y0 j (by rw [z, map_zero])
  have x1 : ι x ≠ 0 := (map_ne_zero_iff _ hι).2 x0
  have t0 : ∀ j, algebraMap R K (x ^ e j) / algebraMap R K (y j) ≠ 0 := fun j =>
    div_ne_zero ((map_ne_zero_iff _ ia).2 (pow_ne_zero _ x0)) (y1 j)
  have φt : ∀ j, φ (algebraMap R K (x ^ e j) / algebraMap R K (y j)) = algebraMap R₁ K₁ (ι x ^ e j) / algebraMap R₁ K₁ (ι (y j)) :=
    fun j => by rw [map_div₀, hφ, hφ, map_pow ι]
  have wt : ∀ i j, (w i).comp φ.injective (algebraMap R K (x ^ e j) / algebraMap R K (y j)) = v i (ι x) ^ e j := fun i j => by
    show w i (φ _) = _
    rw [φt, map_div₀, hw, hw, hy, div_one, map_pow]
  refine rootlessHilbertianOfLiouvilleBound_of_valuationRings I K J U (fun j => algebraMap R K (x ^ e j) / algebraMap R K (y j)) (fun i => (w i).comp φ.injective) t0
    (fun i => by simpa only [wt] using ta i) fun g => ⟨g + 2, fun Δ hΔ hB => by_contra fun n => ?_⟩
  simp only [wt] at hB
  choose B hB using hB
  have fr : ∀ z : K, ∃ a ∈ (algebraMap R K).range, ∃ b ∈ (algebraMap R K).range, z = a / b := fun z => by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := R) z
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h.symm⟩
  obtain ⟨d, -, d0, hd⟩ := den I K _ U (fun j => algebraMap R K (x ^ e j)) (fun j => algebraMap R K (y j)) g fr
    (fun j => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, y1 j⟩) Δ hΔ
  obtain ⟨p, p0, pc, hp⟩ := eqn I K _ U _ (d • Δ) g (g + 1) fr t0 (Submodule.smul_mem _ d hΔ)
    ((Ultrafilter.eventually_not.2 n).mono fun j h => mul_ne_zero d0 h)
  obtain ⟨p', rfl⟩ : ∃ p' : R[X][X], p'.map (mapRingHom (algebraMap R K)) = p := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro i
    exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 (pc i))
  obtain ⟨j₀, c0⟩ : ∃ j₀, (p'.coeff 0).coeff j₀ ≠ 0 := by
    by_contra z
    apply p0
    rw [coeff_map, show p'.coeff 0 = 0 from Polynomial.ext fun j => by_contra fun q => z ⟨j, q⟩, map_zero]
  have sm : ∀ᶠ j in U, ∀ i, w i (φ d) * B i * v i (ι x) ^ e j ≤ 1 := eventually_all.2 fun i =>
    ((ta i).const_mul _).eventually_le_const (by rw [mul_zero]; exact one_pos)
  obtain ⟨j, h1, h2, h3, h4, h5⟩ := (hd.and (hp.and (sm.and ((eventually_all.2 hB).and (hU _ c0))))).exists
  obtain ⟨z, hz⟩ : ∃ z : R₁, algebraMap R₁ K₁ z = φ (d * algebraMap R K (y j) ^ g * Δ j) := by
    let ε := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
      ⟨fun a b h => ia (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
    refine IsIntegrallyClosed.isIntegral_iff.1 (h1.map_of_comp_eq (ι.comp (ε.symm : _ →+* R)) φ (RingHom.ext fun a => ?_))
    obtain ⟨a, rfl⟩ := ε.surjective a
    show algebraMap R₁ K₁ (ι (ε.symm (ε a))) = φ (algebraMap R K a)
    rw [ε.symm_apply_apply, hφ]
  rw [map_mul, map_mul, map_pow, hφ] at hz
  obtain ⟨z', rfl⟩ := (dv z (e j * (g + 1))).2 fun i => by
    rw [← hw, hz, map_mul, map_mul, map_pow, hw, hy, one_pow, mul_one, pow_mul]
    refine (mul_le_mul_of_nonneg_left (h4 i) ((w i).nonneg _)).trans ?_
    rw [pow_succ' _ (g + 1), ← mul_assoc, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg (pow_nonneg ((v i).nonneg _) _) _) (h3 i)
  have m := TwoGeneratedIdeals.constant_coeff_mem_span_pair (K := K₁) regular_pair_quasi_regular (ι x ^ e j) (ι (y j)) z' (p'.map (mapRingHom ι)) (pow_ne_zero _ x1) (y0 j)
    (fun a h => (dv _ _).2 fun i => by simpa only [map_mul, hy, mul_one] using (dv _ _).1 h i) (by
      have a0 : algebraMap R₁ K₁ (ι x ^ e j) ≠ 0 := (map_ne_zero_iff _ ia₁).2 (pow_ne_zero _ x1)
      have b0 : algebraMap R₁ K₁ (ι (y j)) ≠ 0 := (map_ne_zero_iff _ ia₁).2 (y0 j)
      have u : φ ((d • Δ) j / (algebraMap R K (x ^ e j) / algebraMap R K (y j)) ^ (g + 1)) = algebraMap R₁ K₁ (ι (y j) * z') := by
        rw [map_div₀, map_pow, φt, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, div_pow, div_div_eq_mul_div,
          div_eq_iff (pow_ne_zero _ a0)]
        rw [pow_mul, map_mul, map_pow] at hz
        linear_combination (-algebraMap R₁ K₁ (ι (y j))) * hz
      have := congrArg φ h2
      rw [← map_mapRingHom_evalEval, map_zero, u, φt, Polynomial.map_map, mapRingHom_comp,
        show φ.comp (algebraMap R K) = (algebraMap R₁ K₁).comp ι from RingHom.ext hφ] at this
      rwa [Polynomial.map_map, mapRingHom_comp]) j₀
  rw [coeff_map, coe_mapRingHom, coeff_map] at m
  exact h5 m

end HilbertianFields.HilbertianProofs
