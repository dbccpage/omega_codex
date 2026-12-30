import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.DiscreteNorm

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem norm_eq_one_of_mem_primeToPRootsOfUnity₂ {a : PadicAlgCl p} (ha : a ∈ padicPrimeToPRootsOfUnity p) : ‖a‖ = 1 := by
  obtain ⟨m, hm, -, h⟩ := ha
  have h1 : ‖a‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) hm.ne').1 h1

theorem one_mem_primeToPRootsOfUnity : (1 : PadicAlgCl p) ∈ padicPrimeToPRootsOfUnity p :=
  ⟨1, one_pos, hp.out.not_dvd_one, one_pow 1⟩

theorem mul_mem_primeToPRootsOfUnity {a b : PadicAlgCl p} (ha : a ∈ padicPrimeToPRootsOfUnity p) (hb : b ∈ padicPrimeToPRootsOfUnity p) :
    a * b ∈ padicPrimeToPRootsOfUnity p := by
  obtain ⟨m, hm, hpm, ham⟩ := ha
  obtain ⟨n, hn, hpn, hbn⟩ := hb
  refine ⟨m * n, Nat.mul_pos hm hn, fun h => (hp.out.dvd_mul.1 h).elim hpm hpn, ?_⟩
  rw [mul_pow, pow_mul, ham, one_pow, mul_comm m n, pow_mul, hbn, one_pow, one_mul]

variable (p) in
def primeToPRootsSubmonoid : Submonoid (PadicAlgCl p) where
  carrier := padicPrimeToPRootsOfUnity p
  one_mem' := one_mem_primeToPRootsOfUnity
  mul_mem' := mul_mem_primeToPRootsOfUnity

theorem mem_span_primeToPRootsOfUnity_of_mem_maxUnramified {a : PadicAlgCl p} (ha : a ∈ maxUnramified p) :
    a ∈ Submodule.span ℚ_[p] (padicPrimeToPRootsOfUnity p) := by
  have h0 : a ∈ IntermediateField.adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) := ha
  have h1 : a ∈ Algebra.adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) := by
    rw [← IntermediateField.adjoin_toSubalgebra]; exact h0
  have h2 : a ∈ Submodule.span ℚ_[p] (Submonoid.closure (padicPrimeToPRootsOfUnity p) : Set (PadicAlgCl p)) := by
    rw [← Algebra.adjoin_eq_span]; exact h1
  refine Submodule.span_mono (fun x hx => ?_) h2
  exact (Submonoid.closure_le (S := primeToPRootsSubmonoid p)).2 (fun y hy => hy) hx

variable (p) in
def rootsOfUnityIntegralSpan : AddSubgroup (PadicAlgCl p) :=
  AddSubgroup.closure {x | ∃ c : ℚ_[p], ‖c‖ ≤ 1 ∧ ∃ u ∈ padicPrimeToPRootsOfUnity p, x = c • u}

theorem norm_le_one_of_mem_rootsOfUnityIntegralSpan {b : PadicAlgCl p} (hb : b ∈ rootsOfUnityIntegralSpan p) : ‖b‖ ≤ 1 := by
  refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hb
  · obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [norm_smul, norm_eq_one_of_mem_primeToPRootsOfUnity₂ hu, mul_one]; exact hc
  · simp
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  · rwa [norm_neg]

theorem smul_mem_rootsOfUnityIntegralSpan {d : ℚ_[p]} (hd : ‖d‖ ≤ 1) {b : PadicAlgCl p} (hb : b ∈ rootsOfUnityIntegralSpan p) :
    d • b ∈ rootsOfUnityIntegralSpan p := by
  refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hb
  · obtain ⟨c, hc, u, hu, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨d * c, ?_, u, hu, (mul_smul d c u).symm⟩
    rw [norm_mul]; exact mul_le_one₀ hd (norm_nonneg _) hc
  · rw [smul_zero]; exact zero_mem _
  · rw [smul_add]; exact add_mem hx hy
  · rw [smul_neg]; exact neg_mem hx

theorem padicNorm_p_pow_le_one (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

theorem padic_exists_norm_prime_pow_mul_le_one (c : ℚ_[p]) : ∃ j : ℕ, ‖(p : ℚ_[p]) ^ j * c‖ ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (‖c‖ + 1)⁻¹ by positivity)
    (Padic.norm_p_lt_one (p := p))
  refine ⟨j, ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖c‖ ≤ ‖c‖ + 1 := by linarith
  calc ‖(p : ℚ_[p])‖ ^ j * ‖c‖ ≤ (‖c‖ + 1)⁻¹ * (‖c‖ + 1) :=
        mul_le_mul hj.le h1 (norm_nonneg _) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem exists_prime_pow_smul_mem_rootsOfUnityIntegralSpan {a : PadicAlgCl p} (ha : a ∈ Submodule.span ℚ_[p] (padicPrimeToPRootsOfUnity p)) :
    ∃ k : ℕ, (p : ℚ_[p]) ^ k • a ∈ rootsOfUnityIntegralSpan p := by
  refine Submodule.span_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun c x _ hx => ?_) ha
  · exact ⟨0, AddSubgroup.subset_closure ⟨1, by simp, x, hx, by simp⟩⟩
  · exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
  · obtain ⟨k1, h1⟩ := hx
    obtain ⟨k2, h2⟩ := hy
    refine ⟨k1 + k2, ?_⟩
    have e : (p : ℚ_[p]) ^ (k1 + k2) • (x + y) =
        (p : ℚ_[p]) ^ k2 • ((p : ℚ_[p]) ^ k1 • x) + (p : ℚ_[p]) ^ k1 • ((p : ℚ_[p]) ^ k2 • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm k2 k1]
    rw [e]
    exact add_mem (smul_mem_rootsOfUnityIntegralSpan (padicNorm_p_pow_le_one k2) h1) (smul_mem_rootsOfUnityIntegralSpan (padicNorm_p_pow_le_one k1) h2)
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨j, hj⟩ := padic_exists_norm_prime_pow_mul_le_one c
    refine ⟨j + k, ?_⟩
    have e : (p : ℚ_[p]) ^ (j + k) • (c • x) = ((p : ℚ_[p]) ^ j * c) • ((p : ℚ_[p]) ^ k • x) := by
      rw [smul_smul, smul_smul, pow_add]; ring_nf
    rw [e]
    exact smul_mem_rootsOfUnityIntegralSpan hj hk

variable (p) in
def integralSpanReduction : Prop :=
  ∀ b ∈ rootsOfUnityIntegralSpan p, ‖b‖ < 1 → (p : ℚ_[p])⁻¹ • b ∈ rootsOfUnityIntegralSpan p

theorem exists_norm_eq_inv_pow_of_mem_rootsOfUnityIntegralSpan (hB : integralSpanReduction p) (N : ℕ) :
    ∀ b ∈ rootsOfUnityIntegralSpan p, ((p : ℝ) ^ N)⁻¹ ≤ ‖b‖ → ∃ n : ℕ, ‖b‖ = ((p : ℝ) ^ n)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  induction N with
  | zero =>
    intro b hb hN
    refine ⟨0, ?_⟩
    simp only [pow_zero, inv_one] at hN ⊢
    exact le_antisymm (norm_le_one_of_mem_rootsOfUnityIntegralSpan hb) hN
  | succ N ih =>
    intro b hb hN
    by_cases h : ‖b‖ < 1
    · have hb' := hB b hb h
      have hn' : ‖(p : ℚ_[p])⁻¹ • b‖ = p * ‖b‖ := by
        rw [norm_smul, norm_inv, Padic.norm_p, inv_inv]
      obtain ⟨n, hn⟩ := ih _ hb' (by
        rw [hn']
        rw [pow_succ, mul_inv] at hN
        calc ((p : ℝ) ^ N)⁻¹ = p * (((p : ℝ) ^ N)⁻¹ * (p : ℝ)⁻¹) := by field_simp
          _ ≤ p * ‖b‖ := mul_le_mul_of_nonneg_left hN hp0.le)
      refine ⟨n + 1, ?_⟩
      rw [hn'] at hn
      rw [pow_succ, mul_inv]
      field_simp at hn ⊢
      linarith
    · exact ⟨0, by simp only [pow_zero, inv_one]; exact le_antisymm (norm_le_one_of_mem_rootsOfUnityIntegralSpan hb) (not_lt.1 h)⟩

theorem discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (hB : integralSpanReduction p) :
    ∀ a ∈ maxUnramified p, a ≠ 0 → ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ n := by
  intro a ha ha0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨k, hk⟩ := exists_prime_pow_smul_mem_rootsOfUnityIntegralSpan (mem_span_primeToPRootsOfUnity_of_mem_maxUnramified ha)
  have hb0 : (p : ℚ_[p]) ^ k • a ≠ 0 :=
    smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) ha0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hb0) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨n, hn⟩ := exists_norm_eq_inv_pow_of_mem_rootsOfUnityIntegralSpan hB N _ hk (by rw [← inv_pow]; exact hN.le)
  rw [norm_smul, norm_pow, Padic.norm_p] at hn
  refine ⟨(k : ℤ) - n, ?_⟩
  rw [zpow_sub₀ hp0.ne', zpow_natCast, zpow_natCast]
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
  rw [inv_pow] at hn
  field_simp at hn ⊢
  linarith

theorem unramifiedGaloisData_of_integralSpanReduction (hB : integralSpanReduction p)
    (K'_res : ∀ P : Polynomial (completedMaxUnramified p), P.Monic → 0 < P.natDegree →
      (∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) →
      ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1)
    (KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
      ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
        (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
        (∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ k : ℤ,
          ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
        (∀ z ∈ E, ∃ a : Fin (Module.finrank (completedMaxUnramified p) E) → ℂ_[p], (∀ i, a i ∈ completedMaxUnramified p) ∧
          z = ∑ i, a i * vp ^ (i : ℕ)))
    (galK : ∀ (L : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) L →
      IsGalois (completedMaxUnramified p) L →
      ∀ e : L ≃ₐ[completedMaxUnramified p] L, ∃ σ : padicInertiaSubgroup p, ∀ y : L, σ • (y : ℂ_[p]) = (e y : ℂ_[p])) :
    unramifiedDiscreteProps p :=
  ⟨discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ hB, K'_res, KPrimeExtensionsTotallyRamified, galK⟩

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0
