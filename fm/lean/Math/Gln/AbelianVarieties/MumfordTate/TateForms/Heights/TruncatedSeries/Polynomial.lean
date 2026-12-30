import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem low_sum_monomial {V ι : Type} (t : Finset ι) (m : ι → V →₀ ℕ) (a : ι → ℤ) (s : ℕ)
    (hm : Set.InjOn m t) (hd : ∀ x ∈ t, (m x).degree ≤ s) (ha : ∀ x ∈ t, |a x| ≤ 2 ^ s) :
    Low s (∑ x ∈ t, monomial (m x) (a x)) := by
  classical
  refine ⟨(totalDegree_finset_sum _ _).trans (Finset.sup_le fun x hx => (totalDegree_monomial_le _ _).trans ?_), fun μ => ?_⟩
  · exact hd x hx
  · rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases h : ∃ x ∈ t, m x = μ
    · obtain ⟨x, hx, rfl⟩ := h
      rw [Finset.sum_eq_single x (fun y hy hyx => if_neg fun e => hyx (hm hy hx e)) (fun h => absurd hx h), if_pos rfl]
      exact ha x hx
    · rw [Finset.sum_eq_zero fun x hx => if_neg fun e => h ⟨x, hx, e⟩]
      simp

theorem low_rename_of_injective {V W : Type} (e : V → W) (he : Function.Injective e) {s : ℕ} {F : MvPolynomial V ℤ}
    (hF : Low s F) : Low s (rename e F) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hF.1, fun μ => ?_⟩
  by_cases h : ∃ ν, Finsupp.mapDomain e ν = μ
  · obtain ⟨ν, rfl⟩ := h
    rw [coeff_rename_mapDomain e he]
    exact hF.2 ν
  · rw [coeff_rename_eq_zero e F μ fun ν hν => absurd ⟨ν, hν⟩ h]
    simp

theorem houseBound_le_mono {K : Type} [Field K] {a b : ℕ} {x : 𝓞 K} (hab : a ≤ b) (hx : HouseBound a x) : HouseBound b x :=
  fun σ => (hx σ).trans (pow_le_pow_right₀ (by norm_num) hab)

theorem houseBound_mul {K : Type} [Field K] {a b : ℕ} {x y : 𝓞 K} (hx : HouseBound a x) (hy : HouseBound b y) :
    HouseBound (a + b) (x * y) := fun σ => by
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul, pow_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (by positivity)

theorem houseBound_pow {K : Type} [Field K] {a : ℕ} {x : 𝓞 K} (n : ℕ) (hx : HouseBound a x) : HouseBound (a * n) (x ^ n) := fun σ => by
  rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, norm_pow, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) n

theorem exists_houseBound_integer {K : Type} [Field K] [NumberField K] (x : 𝓞 K) : ∃ h, HouseBound h x := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (∑ σ : K →+* ℂ, ‖σ x‖) (by norm_num : (1 : ℝ) < 2)
  exact ⟨h, fun σ => (Finset.single_le_sum (f := fun σ : K →+* ℂ => ‖σ x‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ σ)).trans hh.le⟩

theorem exists_houseBound_family {K ι : Type} [Field K] [NumberField K] [Fintype ι] (x : ι → 𝓞 K) : ∃ h, ∀ i, HouseBound h (x i) := by
  choose h hh using fun i => exists_houseBound_integer (x i)
  exact ⟨∑ i, h i, fun i => houseBound_le_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hh i)⟩

theorem exists_int_polynomial_simple_root {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ Q : Polynomial ℤ, Polynomial.aeval x Q = 0 ∧ Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 := by
  have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ x)
  have hb0 : (b : K) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ x), ?_, ?_⟩
  · rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, zsmul_eq_mul]
    simp [minpoly.aeval]
  · rw [← Polynomial.aeval_map_algebraMap ℚ, ← Polynomial.derivative_map, hQ, zsmul_eq_mul, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_intCast, zero_mul, zero_add, map_mul, map_intCast]
    exact mul_ne_zero hb0 ((minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x))

theorem sum_range_coeff_mul_pow_eq_aeval {A : Type} [CommRing A] {Cm : ℕ} (q : Polynomial ℤ) (hq : q.natDegree ≤ Cm) (x : A) :
    ∑ n ∈ Finset.range (Cm + 1), algebraMap ℤ A (q.coeff n) * x ^ n = Polynomial.aeval x q := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  simp [Algebra.smul_def]

theorem aeval_monomial_single_add_mapDomain {Γ I A : Type} [CommRing A] (g : Γ → A) (ξ : I → A) (γ : Γ) (n : ℕ) (β : I →₀ ℕ) (c : ℤ) :
    aeval (Sum.elim g ξ) (monomial (Finsupp.single (Sum.inl γ) n + Finsupp.mapDomain Sum.inr β) c) =
      algebraMap ℤ A c * (g γ ^ n * β.prod fun j k => ξ j ^ k) := by
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem aeval_centre_eq_centre_algebraMap {I A K : Type} [Field K] [CommRing A] [Algebra K A] {B : ℕ} (κ : ℕ) (g g' : Option I → K) (u : K)
    (ξ : I → A) (a : Ax (Option I) I B) :
    aeval ξ (cen κ (fun γ => C (g γ)) (fun γ => C (g' γ)) (C u) X a) =
      cen κ (fun γ => algebraMap K A (g γ)) (fun γ => algebraMap K A (g' γ)) (algebraMap K A u) ξ a := by
  rcases a with ((⟨γ, _ | _⟩ | _) | ⟨_ | γ | j, k⟩) <;> simp [cen, aeval_C]

set_option maxHeartbeats 1000000 in
theorem truncatedSeriesPolynomial_of_moving_presentation (h : S.GeneratorAndPrimePowerElement) (h' : S.PolynomialPresentation) : S.TruncatedSeriesPolynomial := by
  classical
  intro K _ _ p _ io I _ z d B hz
  obtain ⟨θ, ϖ, f, Cm, d₀, hd₀, -, -, -, hϖ0, hϖ, hint, hFθ, hdiv, -⟩ := h K p io
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let ι := algebraMap (𝓞 K) K
  let gK : Option I → K := fun γ => γ.elim (ι θ) z
  choose Q hQ0 hQ1 using fun γ => exists_int_polynomial_simple_root (gK γ)
  let g'K : Option I → K := fun γ => (Polynomial.aeval (gK γ) (Polynomial.derivative (Q γ)))⁻¹
  obtain ⟨bm, hbm⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset (Option I ⊕ Option I)) (Sum.elim gK g'K)
  choose mg hmg using fun γ => RingHom.mem_rangeS.mp (hbm (Sum.inl γ) (Finset.mem_univ _))
  choose mg' hmg' using fun γ => RingHom.mem_rangeS.mp (hbm (Sum.inr γ) (Finset.mem_univ _))
  have hmgK : ∀ γ, ι (mg γ) = ι bm * gK γ := fun γ => by rw [hmg γ, Algebra.smul_def]; rfl
  have hmg'K : ∀ γ, ι (mg' γ) = ι bm * g'K γ := fun γ => by rw [hmg' γ, Algebra.smul_def]; rfl
  have hbm0 : (bm : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero bm
  obtain ⟨h₀, hh₀⟩ := exists_houseBound_family (Sum.elim (Sum.elim ![(d₀ : 𝓞 K), (bm : 𝓞 K), θ, 2] mg) mg')
  have hhd : HouseBound h₀ (d₀ : 𝓞 K) := hh₀ (.inl (.inl 0))
  have hhb : HouseBound h₀ (bm : 𝓞 K) := hh₀ (.inl (.inl 1))
  have hhg : ∀ γ, HouseBound h₀ (mg γ) := fun γ => hh₀ (.inl (.inr γ))
  have hhg' : ∀ γ, HouseBound h₀ (mg' γ) := fun γ => hh₀ (.inr γ)
  have hh2 : HouseBound h₀ (2 : 𝓞 K) := hh₀ (.inl (.inl 3))
  have hd₀K : (d₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hd₀
  have hϖK : ι ϖ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hϖ0
  have hϖpos : 0 < ‖io (ι ϖ)‖ := norm_pos_iff.mpr ((map_ne_zero io).mpr hϖK)
  have hdpos : 0 < ‖io (d₀ : K)‖ := norm_pos_iff.mpr ((map_ne_zero io).mpr hd₀K)
  obtain ⟨c₁, hc₁⟩ := pow_unbounded_of_one_lt (∑ γ, ‖io (g'K γ)‖ + (‖io (d₀ : K)‖ * ‖io (ι ϖ)‖)⁻¹) hp
  have hc₁g : ∀ γ, ‖io (g'K γ)‖ ≤ (p : ℝ) ^ c₁ := fun γ => by
    have := Finset.single_le_sum (f := fun γ => ‖io (g'K γ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ γ)
    have : 0 ≤ (‖io (d₀ : K)‖ * ‖io (ι ϖ)‖)⁻¹ := by positivity
    linarith
  have hc₁u : 1 ≤ (p : ℝ) ^ c₁ * (‖io (d₀ : K)‖ * ‖io (ι ϖ)‖) := by
    rw [← inv_le_iff_one_le_mul₀ (by positivity)]
    have : 0 ≤ ∑ γ, ‖io (g'K γ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hgK1 : ∀ γ, ‖io (gK γ)‖ ≤ 1 := by
    rintro (_ | j)
    · exact hint θ
    · exact hz j
  have h2n : ‖io (2 : K)‖ ≤ 1 := by
    have := hint 2
    rwa [RingOfIntegers.coe_eq_algebraMap, map_ofNat] at this
  have hP := h' d B (Option I) I Empty (fun γ => Polynomial.map (algebraMap ℤ (MvPolynomial Empty ℤ)) (Q γ)) some
  obtain ⟨c, hc⟩ : ∃ c, c = Cm * Cm + Cm + 4 * h₀ + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  filter_upwards [hP, eventually_ge_atTop 1] with κ hκ hκ1
  intro J T s L hsκ hT
  have hKB : 1 ≤ κ ^ B := Nat.one_le_pow _ _ hκ1
  obtain ⟨N₀, hN₀0, hN₀h, hTc⟩ := hT
  obtain ⟨R, hRdef⟩ : ∃ R, R = Nat.findGreatest (fun R => ‖io (ι N₀)‖ * (p : ℝ) ^ L ≤ ‖io (ι ϖ)‖ ^ R) (Cm * s) :=
    ⟨_, rfl⟩
  have hN₀le : ‖io (ι N₀)‖ ≤ ‖io (ι N₀)‖ * (p : ℝ) ^ L := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hp.le)
  have hRle : ∀ R', ‖io (ι N₀)‖ * (p : ℝ) ^ L ≤ ‖io (ι ϖ)‖ ^ R' → R' ≤ Cm * s := fun R' hR' =>
    (hdiv s R' N₀ hN₀h (hN₀le.trans hR')).1 hN₀0
  have hRspec : ∀ y : 𝓞 K, ‖io (ι y)‖ ≤ ‖io (ι N₀)‖ * (p : ℝ) ^ L → ‖io (ι y)‖ ≤ ‖io (ι ϖ)‖ ^ R := by
    intro y hy
    by_cases h0 : R = 0
    · rw [h0, pow_zero]; exact hint y
    · rw [hRdef] at h0 ⊢
      obtain ⟨n, -, hn, hn'⟩ : ∃ n, 0 < n ∧ n ≤ Cm * s ∧ ‖io (ι N₀)‖ * (p : ℝ) ^ L ≤ ‖io (ι ϖ)‖ ^ n := by
        by_contra hc'
        push_neg at hc'
        exact h0 (Nat.findGreatest_eq_zero_iff.mpr fun n hn hn' => not_le.mpr (hc' n hn hn'))
      exact hy.trans (Nat.findGreatest_spec (P := fun R => ‖io (ι N₀)‖ * (p : ℝ) ^ L ≤ ‖io (ι ϖ)‖ ^ R) hn hn')
  have hRmax : ‖io (ι ϖ)‖ ^ (R + 1) < ‖io (ι N₀)‖ * (p : ℝ) ^ L := by
    by_contra hc'
    push_neg at hc'
    have := Nat.le_findGreatest (P := fun R => ‖io (ι N₀)‖ * (p : ℝ) ^ L ≤ ‖io (ι ϖ)‖ ^ R) (hRle _ hc') hc'
    rw [← hRdef] at this
    omega
  have hRs : R ≤ Cm * s := hRdef ▸ Nat.findGreatest_le _
  obtain ⟨-, N₁, hN₀N₁, hN₁h⟩ := hdiv s R N₀ hN₀h (hRspec N₀ hN₀le)
  have hN₀K : ι N₀ = ι ϖ ^ R * ι N₁ := by rw [hN₀N₁, map_mul, map_pow]
  have hN₁K : ι N₁ ≠ 0 := by
    intro e
    apply hN₀0
    apply RingOfIntegers.coe_injective
    rw [hN₀K, e, mul_zero, map_zero]
  have hdN : (d₀ : K) * ι N₁ ≠ 0 := mul_ne_zero hd₀K hN₁K
  have hcoef : ∀ a β, ∃ Fp : Polynomial ℤ, Fp.natDegree ≤ Cm ∧ (∀ i, |Fp.coeff i| ≤ 2 ^ (s + Cm * R + Cm)) ∧
      Polynomial.aeval (ι θ) Fp = (d₀ : K) * ι N₁ * (T a).coeff β := by
    intro a β
    obtain ⟨y, hyh, hy⟩ := ((hTc a).2 β).2
    have hy2 : ι y = ι N₀ * (T a).coeff β := hy
    have hyn : ‖io (ι y)‖ ≤ ‖io (ι N₀)‖ * (p : ℝ) ^ L := by
      rw [hy2, map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hTc a).2 β).1 (norm_nonneg _)
    obtain ⟨-, y', hyy', hy'h⟩ := hdiv s R y hyh (hRspec y hyn)
    obtain ⟨Fp, hFd, hFc, hFe⟩ := hFθ (s + Cm * R) y' hy'h
    refine ⟨Fp, hFd, hFc, ?_⟩
    have e1 := congrArg ι hFe
    rw [map_mul, map_natCast, ← Polynomial.aeval_algebraMap_apply K θ Fp] at e1
    have e2 : ι y' = ι N₁ * (T a).coeff β := by
      apply mul_left_cancel₀ (pow_ne_zero R hϖK)
      rw [← map_pow, ← map_mul, ← hyy', hy2, hN₀K, map_pow]
      ring
    rw [← e1, e2, mul_assoc]
  choose Fp hFpd hFpc hFpe using hcoef
  obtain ⟨FN, hFNd, hFNc, hFNe⟩ := hFθ (s + Cm * R) N₁ hN₁h
  have hFNK : Polynomial.aeval (ι θ) FN = (d₀ : K) * ι N₁ := by
    have e1 := congrArg ι hFNe
    rw [map_mul, map_natCast, ← Polynomial.aeval_algebraMap_apply K θ FN] at e1
    exact e1.symm
  have hc1 : 1 ≤ c := by omega
  have hsK : s ≤ κ ^ B := by
    have : s + 1 ≤ c * (s + 1) := Nat.le_mul_of_pos_left _ hc1
    omega
  have hh0K : h₀ ≤ h₀ * κ ^ B := Nat.le_mul_of_pos_right _ hKB
  have hCR : Cm * R ≤ Cm * Cm * κ ^ B := by
    calc Cm * R ≤ Cm * (Cm * s) := Nat.mul_le_mul_left _ hRs
      _ ≤ Cm * (Cm * κ ^ B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsK)
      _ = Cm * Cm * κ ^ B := by ring
  have norms_le_uniformBound : ∀ t, t ≤ 2 * h₀ + (s + Cm * R) + 2 * (h₀ * κ ^ B) → t ≤ c * κ ^ B := by
    intro t ht
    have e : c * κ ^ B = Cm * Cm * κ ^ B + Cm * κ ^ B + 4 * (h₀ * κ ^ B) + c₁ * κ ^ B + κ ^ B := by rw [hc]; ring
    rw [e]
    linarith [Nat.zero_le (Cm * κ ^ B), Nat.zero_le (c₁ * κ ^ B)]
  have hlow : s + Cm * R + Cm ≤ κ ^ B := by
    have : Cm * R ≤ Cm * Cm * s := by
      calc Cm * R ≤ Cm * (Cm * s) := Nat.mul_le_mul_left _ hRs
        _ = Cm * Cm * s := by ring
    have e : c * (s + 1) = Cm * Cm * s + Cm * Cm + Cm * s + Cm + 4 * h₀ * s + 4 * h₀ + c₁ * s + c₁ + s + 1 := by rw [hc]; ring
    rw [e] at hsκ
    linarith [Nat.zero_le (Cm * Cm), Nat.zero_le (Cm * s), Nat.zero_le (4 * h₀ * s), Nat.zero_le (c₁ * s)]
  let uK : K := ((d₀ : K) * ι N₁)⁻¹
  have hu : ‖io uK‖ ≤ (p : ℝ) ^ (L + c) := by
    have hN1 : ‖io (ι ϖ)‖ < ‖io (ι N₁)‖ * (p : ℝ) ^ L := by
      rw [hN₀K, map_mul, map_pow, norm_mul, norm_pow, pow_succ, mul_assoc] at hRmax
      exact lt_of_mul_lt_mul_left hRmax (pow_pos hϖpos R).le
    have hpc : (p : ℝ) ^ (L + c₁) ≤ (p : ℝ) ^ (L + c) := pow_le_pow_right₀ hp.le (by omega)
    refine le_trans ?_ hpc
    show ‖io ((d₀ : K) * ι N₁)⁻¹‖ ≤ _
    rw [map_inv₀, norm_inv, inv_le_iff_one_le_mul₀ (by rw [map_mul, norm_mul]; exact mul_pos hdpos (norm_pos_iff.mpr ((map_ne_zero io).mpr hN₁K)))]
    rw [map_mul, norm_mul, pow_add]
    have h3 : (p : ℝ) ^ c₁ * (‖io (d₀ : K)‖ * ‖io (ι ϖ)‖) ≤ (p : ℝ) ^ c₁ * ‖io (d₀ : K)‖ * (‖io (ι N₁)‖ * (p : ℝ) ^ L) := by
      rw [mul_assoc]
      gcongr
    exact (hc₁u.trans h3).trans (le_of_eq (by ring))
  have hpLc : 1 ≤ (p : ℝ) ^ (L + c) := one_le_pow₀ hp.le
  have hpc₁ : (p : ℝ) ^ c₁ ≤ (p : ℝ) ^ (L + c) := pow_le_pow_right₀ hp.le (by omega)
  let N' : 𝓞 K := (d₀ : 𝓞 K) * N₁ * (bm : 𝓞 K) ^ κ ^ B
  have hN'K : ι N' = (d₀ : K) * ι N₁ * ι bm ^ κ ^ B := by simp [N']
  have hN'0 : N' ≠ 0 := by
    intro e
    have := congrArg ι e
    rw [hN'K, map_zero] at this
    exact mul_ne_zero hdN (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.mpr hbm0)) this
  have hN'h : HouseBound (c * κ ^ B) N' :=
    houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.zero_le (h₀ * κ ^ B)])) (houseBound_mul (houseBound_mul hhd hN₁h) (houseBound_pow _ hhb))
  refine ⟨cen κ (fun γ => C (gK γ)) (fun γ => C (g'K γ)) (C uK) X, ⟨N', hN'0, hN'h, fun a => ?_⟩, fun i => ?_⟩
  · have hform : (∃ x : K, cen κ (fun γ => C (gK γ)) (fun γ => C (g'K γ)) (C uK) X a = C x ∧
        ‖io x‖ ≤ (p : ℝ) ^ (L + c) ∧ ∃ y : 𝓞 K, HouseBound (c * κ ^ B) y ∧ ι y = ι N' * x) ∨
        ∃ j e, e ≤ κ ^ B ∧ cen κ (fun γ => C (gK γ)) (fun γ => C (g'K γ)) (C uK) X a = X j ^ e := by
      obtain ⟨E, hE⟩ : ∃ E, κ ^ B = E + 1 := ⟨κ ^ B - 1, by omega⟩
      rcases a with ((⟨γ, _ | _⟩ | _) | ⟨γo, k⟩)
      · refine .inl ⟨g'K γ, rfl, (hc₁g γ).trans hpc₁, (d₀ : 𝓞 K) * N₁ * (bm : 𝓞 K) ^ E * mg' γ,
          houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.mul_le_mul_left h₀ (show E ≤ κ ^ B by omega)]))
            (houseBound_mul (houseBound_mul (houseBound_mul hhd hN₁h) (houseBound_pow _ hhb)) (hhg' γ)), ?_⟩
        rw [hN'K, hE]
        simp only [map_mul, map_pow, map_natCast, hmg'K]
        ring
      · refine .inl ⟨gK γ, rfl, (hgK1 γ).trans hpLc, (d₀ : 𝓞 K) * N₁ * (bm : 𝓞 K) ^ E * mg γ,
          houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.mul_le_mul_left h₀ (show E ≤ κ ^ B by omega)]))
            (houseBound_mul (houseBound_mul (houseBound_mul hhd hN₁h) (houseBound_pow _ hhb)) (hhg γ)), ?_⟩
        rw [hN'K, hE]
        simp only [map_mul, map_pow, map_natCast, hmgK]
        ring
      · refine .inl ⟨uK, rfl, hu, (bm : 𝓞 K) ^ κ ^ B,
          houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.zero_le (Cm * R), Nat.zero_le (h₀ * κ ^ B)])) (houseBound_pow _ hhb), ?_⟩
        rw [hN'K, map_pow]
        show ι bm ^ κ ^ B = (d₀ : K) * ι N₁ * ι bm ^ κ ^ B * ((d₀ : K) * ι N₁)⁻¹
        rw [mul_right_comm, mul_inv_cancel₀ hdN, one_mul]
      · have hek : κ ^ ((k : ℕ) + 1) ≤ κ ^ B := Nat.pow_le_pow_right hκ1 k.isLt
        obtain ⟨D, hD⟩ : ∃ D, κ ^ B = D + κ ^ ((k : ℕ) + 1) := ⟨κ ^ B - κ ^ ((k : ℕ) + 1), by omega⟩
        have hDh : h₀ * D + h₀ * κ ^ ((k : ℕ) + 1) = h₀ * κ ^ B := by rw [← mul_add, ← hD]
        rcases γo with _ | γ | j
        · refine .inl ⟨2 ^ κ ^ ((k : ℕ) + 1), by rw [map_pow, map_ofNat]; rfl, by
            rw [map_pow, norm_pow]; exact (pow_le_one₀ (norm_nonneg _) h2n).trans hpLc,
            N' * 2 ^ κ ^ ((k : ℕ) + 1),
            houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.zero_le (h₀ * D), Nat.zero_le (Cm * R), Nat.zero_le (h₀ * κ ^ B), hDh])) (houseBound_mul (houseBound_mul (houseBound_mul hhd hN₁h) (houseBound_pow _ hhb))
              (houseBound_pow _ hh2)), ?_⟩
          rw [map_mul, map_pow, map_ofNat]
        · refine .inl ⟨gK γ ^ κ ^ ((k : ℕ) + 1), by rw [map_pow]; rfl, by
            rw [map_pow, norm_pow]; exact (pow_le_one₀ (norm_nonneg _) (hgK1 γ)).trans hpLc,
            (d₀ : 𝓞 K) * N₁ * (bm : 𝓞 K) ^ D * mg γ ^ κ ^ ((k : ℕ) + 1),
            houseBound_le_mono (norms_le_uniformBound _ (by linarith [Nat.zero_le (h₀ * D), Nat.zero_le (Cm * R), Nat.zero_le (h₀ * κ ^ B), hDh])) (houseBound_mul (houseBound_mul (houseBound_mul hhd hN₁h) (houseBound_pow _ hhb))
              (houseBound_pow _ (hhg γ))), ?_⟩
          rw [hN'K, hD]
          simp only [map_mul, map_pow, map_natCast, hmgK]
          ring
        · exact .inr ⟨j, _, hek, rfl⟩
    rcases hform with ⟨x, hx, hxn, y, hyh, hy⟩ | ⟨j, e, he, hx⟩
    · rw [hx]
      refine ⟨by simp, fun β => ?_⟩
      rw [coeff_C]
      split_ifs
      · exact ⟨hxn, y, hyh, hy⟩
      · refine ⟨by rw [map_zero, norm_zero]; positivity, 0, fun σ => ?_, ?_⟩
        · rw [RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero, norm_zero]; positivity
        · rw [mul_zero, RingOfIntegers.coe_eq_algebraMap, map_zero]
    · rw [hx]
      refine ⟨by rw [totalDegree_X_pow]; exact he.trans (Nat.le_mul_of_pos_left _ hc1), fun β => ?_⟩
      rw [X_pow_eq_monomial, coeff_monomial]
      split_ifs
      · exact ⟨by rw [map_one, norm_one]; exact hpLc, N', hN'h, (mul_one _).symm⟩
      · refine ⟨by rw [map_zero, norm_zero]; positivity, 0, fun σ => ?_, ?_⟩
        · rw [RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero, norm_zero]; positivity
        · rw [mul_zero, RingOfIntegers.coe_eq_algebraMap, map_zero]
  ·
    let N : MvPolynomial (Option I) ℤ := ∑ n ∈ Finset.range (Cm + 1), monomial (Finsupp.single none n) (FN.coeff n)
    let F : MvPolynomial (Option I ⊕ I) ℤ := ∑ x ∈ (T i).support ×ˢ Finset.range (Cm + 1),
      monomial (Finsupp.single (Sum.inl none) x.2 + Finsupp.mapDomain Sum.inr x.1) ((Fp i x.1).coeff x.2)
    have hcb : ∀ q : Polynomial ℤ, (∀ j, |q.coeff j| ≤ 2 ^ (s + Cm * R + Cm)) → ∀ j, |q.coeff j| ≤ 2 ^ κ ^ B :=
      fun q hq j => (hq j).trans (pow_le_pow_right₀ (by norm_num) hlow)
    have hLowerBlockUnipotentMaximalIdeal : Low (κ ^ B) N := by
      refine low_sum_monomial _ _ _ _ (fun x _ y _ e => Finsupp.single_injective _ e) (fun x hx => ?_)
        (fun x _ => hcb FN hFNc x)
      rw [Finsupp.degree_single]
      have := Finset.mem_range.mp hx
      omega
    have ev1 : ∀ (β : I →₀ ℕ) n, (Finsupp.single (Sum.inl none) n + Finsupp.mapDomain Sum.inr β : Option I ⊕ I →₀ ℕ) (Sum.inl none) = n := by
      intro β n
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have ev2 : ∀ (β : I →₀ ℕ) n j, (Finsupp.single (Sum.inl none) n + Finsupp.mapDomain Sum.inr β : Option I ⊕ I →₀ ℕ) (Sum.inr j) = β j := by
      intro β n j
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add]
      exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective β j
    have hFlow : Low (κ ^ B) F := by
      refine low_sum_monomial _ _ _ _ (fun x _ y _ e => ?_) (fun x hx => ?_) (fun x _ => hcb _ (hFpc i x.1) x.2)
      · have e1 := ev1 x.1 x.2
        have e2 := ev2 x.1 x.2
        rw [e, ev1] at e1
        simp only [e, ev2] at e2
        exact Prod.ext (Finsupp.ext fun j => (e2 j).symm) e1.symm
      · rw [Finset.mem_product, Finset.mem_range] at hx
        rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain]
        have h1 : x.1.degree ≤ s := (le_totalDegree hx.1).trans (hTc i).1
        omega
    obtain ⟨F', hF'low, hF'⟩ := hκ N F hLowerBlockUnipotentMaximalIdeal hFlow
    have hinj : Function.Injective (Sum.elim (Empty.elim : Empty → I ⊕ Ax (Option I) I B) id) := by
      rintro (e | x) (e' | y) hxy
      · exact e.elim
      · exact e.elim
      · exact e'.elim
      · exact congrArg Sum.inr hxy
    refine ⟨rename (Sum.elim Empty.elim id) F', low_rename_of_injective _ hinj hF'low, ?_⟩
    intro A _ _ 𝔪 ξ o _ ho
    have hev : ∀ (q : Polynomial ℤ) (y : A),
        (Polynomial.map (algebraMap ℤ (MvPolynomial Empty ℤ)) q).eval₂ (aeval (Empty.elim : Empty → A)).toRingHom y =
          Polynomial.aeval y q := by
      intro q y
      rw [Polynomial.eval₂_map, Polynomial.aeval_def]
      congr 1
      exact RingHom.ext_int _ _
    have key := hF' A 𝔪 Empty.elim (fun γ => algebraMap K A (gK γ)) (fun γ => algebraMap K A (g'K γ))
      (algebraMap K A uK) ξ o (fun γ => by
        refine ⟨by rw [hev, Polynomial.aeval_algebraMap_apply, hQ0, map_zero], ?_⟩
        rw [Polynomial.derivative_map, hev, Polynomial.aeval_algebraMap_apply, ← map_mul, inv_mul_cancel₀ (hQ1 γ),
          map_one])
      (by
        show algebraMap K A uK * aeval (algebraMap K A ∘ gK) N = 1
        rw [MvPolynomial.aeval_algebraMap_apply, ← map_mul]
        have : aeval gK N = (d₀ : K) * ι N₁ := by
          rw [← hFNK, ← sum_range_coeff_mul_pow_eq_aeval FN hFNd]
          simp only [N, map_sum, aeval_monomial]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finsupp.prod_single_index (by simp)]
          rfl
        rw [this, inv_mul_cancel₀ hdN, map_one])
      (fun a => by rw [← aeval_centre_eq_centre_algebraMap]; exact ho a)
    have hevF : algebraMap K A uK * aeval (Sum.elim (fun γ => algebraMap K A (gK γ)) ξ) F = aeval ξ (T i) := by
      conv_rhs => rw [(T i).as_sum, map_sum]
      simp only [F, map_sum, Finset.sum_product, Finset.mul_sum, aeval_monomial_single_add_mapDomain]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial, ← Finset.mul_sum]
      have : ∑ n ∈ Finset.range (Cm + 1), algebraMap ℤ A ((Fp i β).coeff n) *
          (algebraMap K A (gK none) ^ n * β.prod fun j k => ξ j ^ k) =
          Polynomial.aeval (algebraMap K A (gK none)) (Fp i β) * β.prod fun j k => ξ j ^ k := by
        rw [← sum_range_coeff_mul_pow_eq_aeval _ (hFpd i β), Finset.sum_mul]
        simp only [mul_assoc]
      rw [this, Polynomial.aeval_algebraMap_apply, ← mul_assoc, ← map_mul]
      congr 2
      show ((d₀ : K) * ι N₁)⁻¹ * Polynomial.aeval (ι θ) (Fp i β) = (T i).coeff β
      rw [hFpe, ← mul_assoc, inv_mul_cancel₀ hdN, one_mul]
    rw [hevF] at key
    simp only [zi, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, aeval_rename]
    convert key using 3
    congr 1
    funext x
    rcases x with e | j | a
    · exact e.elim
    · rfl
    · rfl

end MumfordTateTateForms.LU.S
