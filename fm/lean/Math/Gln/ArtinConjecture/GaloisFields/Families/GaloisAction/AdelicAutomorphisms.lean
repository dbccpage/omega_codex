import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelGaloisStability
variable {K : Type} [Field K] [NumberField K]

theorem v_alg_lt (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (w.adicCompletion K) (x : K)) < 1 ↔ x ∈ w.asIdeal := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact HeightOneSpectrum.valuation_lt_one_iff_mem _ x

theorem v_alg_le (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (w.adicCompletion K) (x : K)) ≤ 1 := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact HeightOneSpectrum.valuation_le_one _ x

theorem nonunit (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletionIntegers K)
    (hx : Valued.v (x : w.adicCompletion K) < 1) : x ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) := by
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have e : (x : w.adicCompletion K) * (u : w.adicCompletion K) = 1 :=
    congrArg (fun y : w.adicCompletionIntegers K => (y : w.adicCompletion K)) hu
  have e2 : Valued.v (x : w.adicCompletion K) * Valued.v (u : w.adicCompletion K) = 1 := by
    rw [← map_mul, e, map_one]
  exact absurd e2 (ne_of_lt (lt_of_le_of_lt
    (mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 u.2)) hx))

theorem unit_of (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletionIntegers K)
    (hx : Valued.v (x : w.adicCompletion K) = 1) : IsUnit x := by
  have h0 : (x : w.adicCompletion K) ≠ 0 := fun e => by rw [e, map_zero] at hx; exact zero_ne_one hx
  let y : w.adicCompletionIntegers K := ⟨(x : w.adicCompletion K)⁻¹,
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [map_inv₀, hx, inv_one])⟩
  have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact IsUnit.of_mul_eq_one y hxy

theorem root (w : HeightOneSpectrum (𝓞 K)) (m : ℕ) {u : w.adicCompletion K} (hu : Valued.v (u - 1) < 1) :
    ∃ t : w.adicCompletion K, t ^ (m * Ideal.absNorm w.asIdeal + 1) = u := by
  set e := m * Ideal.absNorm w.asIdeal + 1 with he
  have hem : (e : 𝓞 K) ∉ w.asIdeal := fun h => by
    refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h2 : ((m * Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K) ∈ w.asIdeal := by
      push_cast; exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)
    have := sub_mem h h2
    rw [he] at this
    simpa using this
  have hv : Valued.v ((e : ℕ) : w.adicCompletion K) = 1 := by
    refine le_antisymm ?_ (not_lt.1 fun h => hem ((v_alg_lt w _).1 ?_))
    · simpa using v_alg_le w (e : 𝓞 K)
    · simpa using h
  have hu1 : Valued.v u ≤ 1 := by
    have : u = (u - 1) + 1 := by ring
    rw [this]
    exact Valued.v.map_add_le hu.le (by simp)
  let U : w.adicCompletionIntegers K := ⟨u, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu1⟩
  have hc := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 K) K w
  have hh := IsAdicComplete.henselianRing (w.adicCompletionIntegers K)
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers K))
  obtain ⟨r, hr, -⟩ := hh.is_henselian (X ^ e - C U) (monic_X_pow_sub_C U (Nat.succ_ne_zero _)) 1
    (by
      simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C]
      refine nonunit w _ ?_
      push_cast
      rwa [Valuation.map_sub_swap])
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X,
        one_pow, mul_one]
      refine (unit_of w _ ?_).map _
      simpa using hv)
  refine ⟨(r : w.adicCompletion K), ?_⟩
  have h1 : r ^ e = U := by simpa [IsRoot, sub_eq_zero] using hr
  simpa using congrArg (fun y : w.adicCompletionIntegers K => (y : w.adicCompletion K)) h1

section iso
variable {w w' : HeightOneSpectrum (𝓞 K)} (φ : w.adicCompletion K ≃+* w'.adicCompletion K)

theorem map_one_unit {u : w.adicCompletion K} (hu : Valued.v (u - 1) < 1) : Valued.v (φ u) = 1 := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have h0 : Valued.v (φ u) ≠ 0 := by simpa using hu0
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Valued.v (φ u) = WithZero.exp d := ⟨_, (WithZero.exp_log h0).symm⟩
  obtain ⟨t, ht⟩ := root w d.natAbs hu
  have ht0 : Valued.v (φ t) ≠ 0 := by
    intro h
    have : t = 0 := by simpa using h
    simp [this] at ht
    exact hu0 ht.symm
  obtain ⟨d', hd'⟩ : ∃ d : ℤ, Valued.v (φ t) = WithZero.exp d := ⟨_, (WithZero.exp_log ht0).symm⟩
  have h1 : d = ((d.natAbs * Ideal.absNorm w.asIdeal + 1 : ℕ) : ℤ) * d' := by
    have := congrArg (fun x => Valued.v (φ x)) ht
    rw [map_pow, map_pow, hd, hd', ← WithZero.exp_nsmul, WithZero.exp_inj] at this
    simp only [nsmul_eq_mul] at this
    exact this.symm
  have hN : 0 < Ideal.absNorm w.asIdeal := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h2 : d = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := ((d.natAbs * Ideal.absNorm w.asIdeal + 1 : ℕ) : ℤ)) ⟨d', h1⟩ ?_
    rw [Int.natAbs_natCast]
    have := Nat.le_mul_of_pos_right d.natAbs hN
    omega
  rw [hd, h2, WithZero.exp_zero]

theorem exists_unif (w : HeightOneSpectrum (𝓞 K)) : ∃ π : w.adicCompletion K, Valued.v π = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  exact ⟨algebraMap K (w.adicCompletion K) π, by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]⟩

theorem map_lt_le {x : w.adicCompletion K} (hx : Valued.v x < 1) : Valued.v (φ x) ≤ 1 := by
  have h := map_one_unit φ (u := 1 + x) (by simpa using hx)
  have e : φ x = φ (1 + x) - 1 := by rw [map_add, map_one]; ring
  rw [e]
  exact Valued.v.map_sub_le h.le (by simp)

theorem map_le_one {x : w.adicCompletion K} (hx : Valued.v x ≤ 1) : Valued.v (φ x) ≤ 1 := by
  obtain ⟨π, hπ⟩ := exists_unif w
  have hπ1 : Valued.v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hb : ∀ k : ℕ, Valued.v (φ π) * Valued.v (φ x) ^ k ≤ 1 := fun k => by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
    refine map_lt_le φ ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hx k)) hπ1
  have hπ0 : Valued.v (φ π) ≠ 0 := by
    intro h
    have : π = 0 := by simpa using h
    rw [this, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  by_contra h
  rw [not_le] at h
  obtain ⟨a, ha⟩ : ∃ d : ℤ, Valued.v (φ π) = WithZero.exp d := ⟨_, (WithZero.exp_log hπ0).symm⟩
  obtain ⟨b, hb'⟩ : ∃ d : ℤ, Valued.v (φ x) = WithZero.exp d :=
    ⟨_, (WithZero.exp_log (fun e => by rw [e] at h; exact not_lt_zero' h)).symm⟩
  rw [hb', ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  have := hb (a.natAbs + 1)
  rw [ha, hb', ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, nsmul_eq_mul] at this
  have h3 : ((a.natAbs + 1 : ℕ) : ℤ) ≤ ((a.natAbs + 1 : ℕ) : ℤ) * b := le_mul_of_one_le_right (by positivity) (by omega)
  omega

theorem map_le_iff (x : w.adicCompletion K) : Valued.v (φ x) ≤ 1 ↔ Valued.v x ≤ 1 :=
  ⟨fun h => by simpa using map_le_one φ.symm h, map_le_one φ⟩

theorem map_lt_iff (x : w.adicCompletion K) : Valued.v (φ x) < 1 ↔ Valued.v x < 1 := by
  have key : ∀ {w w' : HeightOneSpectrum (𝓞 K)} (φ : w.adicCompletion K ≃+* w'.adicCompletion K)
      (x : w.adicCompletion K), Valued.v x = 1 → Valued.v (φ x) = 1 := fun {w w'} φ x h => by
    refine le_antisymm (map_le_one φ h.le) ?_
    have h2 := map_le_one φ (x := x⁻¹) (by simp [h])
    rw [map_inv₀, map_inv₀] at h2
    exact (inv_le_one₀ (zero_lt_iff.2 (by intro e; have : x = 0 := by simpa using e
                                          simp [this] at h))).1 h2
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, map_le_iff φ]
  exact and_congr_right fun _ => ⟨fun h e => h (key φ x e), fun h e => h (by simpa using key φ.symm _ e)⟩

theorem map_mono {y t : w.adicCompletion K} (h : Valued.v y ≤ Valued.v t) : Valued.v (φ y) ≤ Valued.v (φ t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : y = 0 := by simpa using h
    simp [this]
  · have h1 : Valued.v (y / t) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le'
    have h2 := map_le_one φ h1
    rw [map_div₀, map_div₀] at h2
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using ht))).1 h2

theorem map_le_exp {y : w.adicCompletion K} {c : ℕ} (h : Valued.v y ≤ WithZero.exp (-(c : ℤ))) :
    Valued.v (φ y) ≤ WithZero.exp (-(c : ℤ)) := by
  obtain ⟨π, hπ⟩ := exists_unif w
  have e : WithZero.exp (-(c : ℤ)) = Valued.v (π ^ c) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]; simp
  have h1 := map_mono φ (h.trans_eq e)
  have h2 : Valued.v (φ π) ≤ WithZero.exp (-1 : ℤ) := by
    have h3 : Valued.v (φ π) < 1 := (map_lt_iff φ π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    rcases eq_or_ne (Valued.v (φ π)) 0 with h0 | h0
    · rw [h0]; exact zero_le'
    · rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h3
      rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega
  rw [map_pow, map_pow] at h1
  refine h1.trans ((pow_le_pow_left' h2 c).trans_eq ?_)
  rw [← WithZero.exp_nsmul]; simp

end iso

section adele
def es (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  ⟨Pi.single w x, Filter.eventually_cofinite.2 ((Set.finite_singleton w).subset fun v hv => by
    by_contra h
    refine hv ?_
    rw [Pi.single_eq_of_ne h]
    exact zero_mem _)⟩

theorem es_apply_self (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) : es w x w = x := Pi.single_eq_same w x

theorem es_apply_of_ne (w v : HeightOneSpectrum (𝓞 K)) (h : v ≠ w) (x : w.adicCompletion K) : es w x v = 0 := Pi.single_eq_of_ne h x

theorem finiteAdele_ext {g h : FiniteAdeleRing (𝓞 K) K} (e : ∀ v, g v = h v) : g = h := RestrictedProduct.ext _ _ e

theorem mul_singleAdele₃ (w : HeightOneSpectrum (𝓞 K)) (g : FiniteAdeleRing (𝓞 K) K) (x : w.adicCompletion K) :
    g * es w x = es w (g w * x) := finiteAdele_ext fun v => by
  change g v * es w x v = es w (g w * x) v
  rcases eq_or_ne v w with rfl | h
  · rw [es_apply_self, es_apply_self]
  · rw [es_apply_of_ne _ _ h, es_apply_of_ne _ _ h, mul_zero]

theorem places (a : FiniteAdeleRing (𝓞 K) K ≃+* FiniteAdeleRing (𝓞 K) K) (w' : HeightOneSpectrum (𝓞 K)) :
    ∃ (w : HeightOneSpectrum (𝓞 K)) (φ : w.adicCompletion K ≃+* w'.adicCompletion K), ∀ g, a g w' = φ (g w) := by
  set e := a.symm (es w' 1) with he
  have hne : es w' (1 : w'.adicCompletion K) ≠ 0 := fun h => one_ne_zero (α := w'.adicCompletion K) (by
    rw [← es_apply_self w' (1 : w'.adicCompletion K), h]; rfl)
  have hee : e * e = e := by rw [he, ← map_mul, mul_singleAdele₃, es_apply_self, mul_one]
  obtain ⟨w, hw⟩ : ∃ w, e w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (by simpa [he] using (finiteAdele_ext (h := 0) h : e = 0))
  have hw1 : e w = 1 := by
    have : e w * e w = e w := congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z w) hee
    exact mul_right_cancel₀ hw (this.trans (one_mul _).symm)
  have ha : a (es w 1) = es w' 1 := by
    have h1 : e * es w 1 = es w 1 := by rw [mul_singleAdele₃, hw1, one_mul]
    have h2 := congrArg a h1
    rw [map_mul, he, RingEquiv.apply_symm_apply, mul_comm, mul_singleAdele₃] at h2
    have h3 : a (es w 1) w' * a (es w 1) w' = a (es w 1) w' := by
      change (a (es w 1) * a (es w 1)) w' = _
      rw [← map_mul, mul_singleAdele₃, es_apply_self, mul_one]
    rw [mul_one] at h2
    rw [← h2]
    congr 1
    refine mul_right_cancel₀ (fun h0 => ?_) (h3.trans (one_mul _).symm)
    rw [h0] at h2
    have : es w (1 : w.adicCompletion K) = 0 := by
      apply a.injective
      rw [map_zero, ← h2]
      exact finiteAdele_ext fun v => by
        change es w' (0 : w'.adicCompletion K) v = 0
        rcases eq_or_ne v w' with rfl | hv
        · exact es_apply_self _ _
        · exact es_apply_of_ne _ _ hv _
    exact one_ne_zero (α := w.adicCompletion K) (by rw [← es_apply_self w (1 : w.adicCompletion K), this]; rfl)
  have key : ∀ g, a g w' = a (es w (g w)) w' := fun g => by
    have h := congrArg (fun z : FiniteAdeleRing (𝓞 K) K => a z w') (mul_singleAdele₃ w g 1)
    rw [mul_one] at h
    rw [← h]
    change a g w' = a (g * es w 1) w'
    rw [map_mul, ha, mul_singleAdele₃, es_apply_self, mul_one]
  have key' : ∀ g, a.symm g w = a.symm (es w' (g w')) w := fun g => by
    have h := congrArg (fun z : FiniteAdeleRing (𝓞 K) K => a.symm z w) (mul_singleAdele₃ w' g 1)
    rw [mul_one] at h
    rw [← h]
    change a.symm g w = a.symm (g * es w' 1) w
    rw [map_mul, ← he]
    change _ = a.symm g w * e w
    rw [hw1, mul_one]
  refine ⟨w, ⟨⟨fun x => a (es w x) w', fun y => a.symm (es w' y) w, fun x => ?_, fun y => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩, fun g => key g⟩
  · show a.symm (es w' (a (es w x) w')) w = x
    rw [← key', RingEquiv.symm_apply_apply, es_apply_self]
  · show a (es w (a.symm (es w' y) w)) w' = y
    rw [← key, RingEquiv.apply_symm_apply, es_apply_self]
  · have h : es w (x * y) = es w x * es w y := by rw [mul_singleAdele₃, es_apply_self]
    show a (es w (x * y)) w' = a (es w x) w' * a (es w y) w'
    rw [h, map_mul]; rfl
  · have h : es w (x + y) = es w x + es w y := finiteAdele_ext fun v => by
      change es w (x + y) v = es w x v + es w y v
      rcases eq_or_ne v w with rfl | hv
      · simp only [es_apply_self]
      · simp [es_apply_of_ne _ _ hv]
    show a (es w (x + y)) w' = a (es w x) w' + a (es w y) w'
    rw [h, map_add]; rfl

end adele
end ArtinGaloisProofs.LevelGaloisStability
