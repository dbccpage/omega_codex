import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.LaurentFields

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂ AbsoluteGrothendieck.SenDataFromTilt.T1 Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb)

def normFieldLevelUnion (m : ℕ) : Subfield Cb where
  carrier := {z | ∃ m' : ℕ, max m 1 ≤ m' ∧ z ∈ (uniformizerLaurentSubring TD m').topologicalClosure}
  mul_mem' := by
    rintro a b ⟨m1, h1, ha⟩ ⟨m2, h2, hb⟩
    exact ⟨max m1 m2, le_trans h1 (le_max_left _ _),
      Subring.mul_mem _ (em_cl_le TD (le_max_left m1 m2) ha)
        (em_cl_le TD (le_max_right m1 m2) hb)⟩
  one_mem' := ⟨max m 1, le_rfl, Subring.one_mem _⟩
  add_mem' := by
    rintro a b ⟨m1, h1, ha⟩ ⟨m2, h2, hb⟩
    exact ⟨max m1 m2, le_trans h1 (le_max_left _ _),
      Subring.add_mem _ (em_cl_le TD (le_max_left m1 m2) ha)
        (em_cl_le TD (le_max_right m1 m2) hb)⟩
  zero_mem' := ⟨max m 1, le_rfl, Subring.zero_mem _⟩
  neg_mem' := by
    rintro a ⟨m1, h1, ha⟩
    exact ⟨m1, h1, Subring.neg_mem _ ha⟩
  inv_mem' := by
    rintro a ⟨m1, h1, ha⟩
    exact ⟨m1, h1, em_inv' TD ha⟩

theorem laurentUnionDense_holds : laurentUnionDense p TD := by
  intro m x hx ε hε
  obtain ⟨y, hy, hxy⟩ := exists_mem_closure_eps_norm_sub_lt_of_fixed (toPreTiltData TD) x hx (ε / 2) (by linarith)
  have hle : Subfield.closure (Set.range (toPreTiltData TD).eps ∪ primeToPRootsOfUnity p) ≤ normFieldLevelUnion TD m := by
    rw [Subfield.closure_le]
    rintro z (⟨n, rfl⟩ | hz)
    · refine ⟨max n (max m 1), le_max_right _ _, Subring.le_topologicalClosure _ ?_⟩
      exact em_eps_LP TD (le_max_left _ _)
    · exact ⟨max m 1, le_rfl, Subring.le_topologicalClosure _ (em_k_LP TD (Or.inr hz))⟩
  obtain ⟨m', hm', hym⟩ := hle hy
  have hym' : y ∈ closure ((uniformizerLaurentSubring TD m' : Subring Cb) : Set Cb) := hym
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hym' (ε / 2) (by linarith)
  refine ⟨m', le_trans (le_max_left _ _) hm', z, isUniformizerLaurentPoly_L hz, ?_⟩
  rw [dist_eq_norm] at hyz
  calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by ring_nf
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := by ring

theorem norm_zpow_sub_zpow_le_inv_prime_mul {a b : Cb} (hb : b ≠ 0) (h : ‖a - b‖ ≤ (p : ℝ)⁻¹ * ‖b‖) (i : ℤ) :
    ‖a ^ i - b ^ i‖ ≤ (p : ℝ)⁻¹ * ‖b‖ ^ i := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hab : ‖a‖ = ‖b‖ := by
    have h1 : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (ne_of_lt h1)
    rw [sub_add_cancel] at this
    rw [this, max_eq_right h1.le]
  have ha : a ≠ 0 := by rw [← norm_pos_iff, hab]; exact hb0
  have hnat : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (p : ℝ)⁻¹ * ‖b‖ ^ n := by
    intro n
    rcases n with _ | n
    · simp
    rw [← geom_sum₂_mul, norm_mul]
    have hs : ‖∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n + 1 - 1 - j)‖ ≤ ‖b‖ ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul, norm_pow, norm_pow, hab, ← pow_add]
      apply le_of_eq; congr 1; omega
    calc ‖∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n + 1 - 1 - j)‖ * ‖a - b‖
        ≤ ‖b‖ ^ n * ((p : ℝ)⁻¹ * ‖b‖) := mul_le_mul hs h (norm_nonneg _) (by positivity)
      _ = (p : ℝ)⁻¹ * ‖b‖ ^ (n + 1) := by ring
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat n
  · have hbn : b ^ n ≠ 0 := pow_ne_zero _ hb
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_sub_inv han hbn, norm_div, norm_mul,
      norm_pow, norm_pow, hab, norm_sub_rev]
    rw [div_le_iff₀ (by positivity)]
    calc ‖a ^ n - b ^ n‖ ≤ (p : ℝ)⁻¹ * ‖b‖ ^ n := hnat n
      _ = (p : ℝ)⁻¹ * ‖b‖ ^ (-(n : ℤ)) * (‖b‖ ^ n * ‖b‖ ^ n) := by
        rw [zpow_neg, zpow_natCast]; field_simp

theorem gammaActionOnNormField_holds : gammaActionOnNormField p TD := by
  intro m u γ hm hχ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hact : ∀ n, γ • TD.eps n = TD.eps n ^ (1 + p ^ m * u) := fun n => TD.eps_act γ n _ hχ
  set f : Cb →+* Cb := MulSemiringAction.toRingHom (baseGaloisGroup p) Cb γ with hf
  have hfx : ∀ x, f x = γ • x := fun x => rfl
  have hfc : Continuous f := em_smul_cont TD γ
  set b := normFieldUniformizer p TD m with hbdef
  set a := f b with hadef
  have hb0 : b ≠ 0 := tiltUniformizer_ne_zero TD m
  have hae : a = TD.eps m ^ (1 + p ^ m * u) - 1 := by
    rw [hadef, hbdef, normFieldUniformizer, map_sub, map_one, hfx, hact]
  have hn0 : ‖TD.eps 0‖ = 1 := preTiltData_norm_eps (toPreTiltData TD) 0
  have hnm : ‖TD.eps m‖ = 1 := preTiltData_norm_eps (toPreTiltData TD) m
  have hab : ‖a - b‖ ≤ (p : ℝ)⁻¹ * ‖b‖ := by
    have e0 : TD.eps m ^ (p ^ m) = TD.eps 0 := by
      have := em_eps_pow TD 0 m; simpa using this
    have e1 : a - b = TD.eps m * (TD.eps 0 ^ u - 1) := by
      rw [hae, hbdef, normFieldUniformizer, pow_add, pow_one, pow_mul, e0]; ring
    have hg : ‖TD.eps 0 ^ u - 1‖ ≤ ‖normFieldUniformizer p TD 0‖ := by
      rw [← geom_sum_mul, norm_mul, normFieldUniformizer]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_pow, hn0, one_pow]
    rw [e1, norm_mul, hnm, one_mul]
    exact hg.trans (em_vp0_le TD m hm)
  have hLmaps : ∀ y, isUniformizerLaurentPoly TD m y → f y ∈ (uniformizerLaurentSubring TD m).topologicalClosure := by
    rintro y ⟨s, c, hc, rfl⟩
    rw [map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_mul, map_zpow₀, hfx (c i), em_k_fix TD γ (hc i)]
    refine Subring.mul_mem _ (Subring.le_topologicalClosure _ (em_k_LP TD (hc i)))
      (em_zpow TD (Subring.le_topologicalClosure _ ?_) i)
    show isUniformizerLaurentPoly TD m a
    rw [hae]
    exact (uniformizerLaurentSubring TD m).sub_mem ((uniformizerLaurentSubring TD m).pow_mem
      (em_eps_LP TD le_rfl) _) (uniformizerLaurentSubring TD m).one_mem
  have hAbs_norm_pow_four_add_sub_le : ∀ y, isUniformizerLaurentPoly TD m y → ‖f y - y‖ ≤ (p : ℝ)⁻¹ * ‖y‖ := by
    rintro y ⟨s, c, hc, rfl⟩
    by_cases h0 : ∑ i ∈ s, c i * b ^ i = 0
    · rw [h0, map_zero, sub_zero, norm_zero, mul_zero]
    obtain ⟨i0, -, -, -, -, -, -, -, hnorm, hle⟩ := em_lead (TD := TD) s c hc h0
    obtain ⟨hv0, hv1⟩ := norm_tiltUniformizer_pos_and_lt_one TD m
    rw [map_sum, ← Finset.sum_sub_distrib, hnorm]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [map_mul, map_zpow₀, hfx (c i), em_k_fix TD γ (hc i), ← mul_sub, norm_mul]
    by_cases hci : c i = 0
    · rw [hci, norm_zero, zero_mul]; positivity
    rw [em_k_norm (hc i) hci, one_mul]
    refine (norm_zpow_sub_zpow_le_inv_prime_mul hb0 hab i).trans ?_
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hv0 hv1.le (hle i hi hci))
      (by positivity)
  rw [em_Em_eq TD m]
  have hcl : IsClosed ((uniformizerLaurentSubring TD m).topologicalClosure : Set Cb) :=
    Subring.isClosed_topologicalClosure _
  refine ⟨hact, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : x ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb) := hx
    have := map_mem_closure hfc hx' (t := ((uniformizerLaurentSubring TD m).topologicalClosure : Set Cb))
      (fun y hy => hLmaps y hy)
    rwa [hcl.closure_eq] at this
  · have hC : IsClosed {x : Cb | ‖f x - x‖ ≤ (p : ℝ)⁻¹ * ‖x‖} :=
      isClosed_le ((hfc.sub continuous_id).norm) (continuous_const.mul continuous_norm)
    have hx' : x ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb) := hx
    exact closure_minimal (fun y hy => hAbs_norm_pow_four_add_sub_le y hy) hC hx'

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
