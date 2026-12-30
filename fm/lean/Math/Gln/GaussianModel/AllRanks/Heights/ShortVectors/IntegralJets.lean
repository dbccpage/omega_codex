import Gln.GaussianModel.AllRanks.Heights.ShortVectors.PolynomialBasis
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.BinomialCoefficient

namespace Grand.Pencil
open GaussianFoundations Maass RankTwoForms.Planes Filter Polynomial Finset Topology NumberField
open GaussianFoundations.Motives (Qbar)

theorem norm_coeff_prod_le {P : ℂ} {E : ℝ} (S : Multiset ℂ) (h : ∀ c ∈ S, ‖c‖ + 1 ≤ E) (l) :
    ‖(S.map fun c => C P * X + C c).prod.coeff l‖ ≤ E ^ S.card * ‖P‖ ^ l := by
  induction S using Multiset.induction generalizing l with
  | empty => cases l <;> simp [coeff_one]
  | cons c S ih =>
    have ⟨a, b⟩ := Multiset.forall_mem_cons.1 h
    have : 0 ≤ E := by linarith [norm_nonneg c]
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, Multiset.card_cons, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity))
    grw [norm_add_le, norm_mul, norm_mul, ih b, add_one_mul, add_comm, add_le_add_iff_left]
    cases l
    · simp [this]
    · grw [coeff_X_mul, ih b]; exact le_of_eq (by ring)

variable {K : Type} [Field K] [NumberField K] {B : Finset (𝓞 K)} {c : K} {Λ : ℕ} {A R : ℝ}

theorem Binomial.one_le_radius (h : Binomial B c Λ A R) : 1 ≤ R := let ⟨a, m⟩ := card_pos.1 h.pos; by linarith [h.roots a m, house_nonneg (a : K)]

theorem Binomial.exists_jet (h : Binomial B c Λ A R) (e : K →+* Qbar) (s : 𝓞 K) (k l : ℕ) :
    ∃ y : K, (taylor (e s) (Roots.rebase B (fun a => e a) (e c) (X ^ k))).coeff l * Λ ^ l = e y ∧ IsIntegral ℤ y ∧
      house y ≤ R ^ #B * (A * (1 + house (s : K) / R)) ^ k * Λ ^ l := by
  let P : K[X] := (C (Λ : K) * X + C (s : K)) ^ (k % #B) * (∏ a ∈ B, (C (Λ : K) * X + C (s : K) - C (a : K))) ^ (k / #B)
  refine ⟨c ^ (k / #B) * P.coeff l, ?_, ?_, house_le_iff.2 fun σ => ?_⟩
  · rw [← comp_C_mul_X_coeff, ← coeff_C_mul, ← coeff_map]
    congr 1; simp [P, Roots.rebase_pow, Roots.numer, Roots.poly, taylor_apply, Polynomial.prod_comp, Polynomial.map_prod]
  · obtain ⟨g, eq⟩ := h.jets s
    convert (((C (Λ : 𝓞 K) * X + C s) ^ (k % #B) * g ^ (k / #B)).coeff l).isIntegral_coe
    rw [← coeff_C_mul, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, eq]
    congr 1; simp [P, mul_pow, mul_left_comm]
  have ⟨R1, A1, s0⟩ := And.intro h.one_le_radius (And.intro h.one_le (house_nonneg (s : K)))
  have b := norm_coeff_prod_le (P := Λ) (E := house (s : K) + R) (.replicate (k % #B) (σ s) + (k / #B) • B.1.map fun a : 𝓞 K => σ s - σ a) (fun c m => by
    have := norm_embedding_le_house (s : K) σ
    obtain m | m := Multiset.mem_add.1 m
    · rw [Multiset.eq_of_mem_replicate m]; linarith
    · obtain ⟨a, n, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul m)
      linarith [h.roots a n, norm_embedding_le_house (a : K) σ, norm_sub_le (σ s) (σ a)]) l
  rw [show Multiset.prod _ = P.map σ by
    simp only [P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
    simp [Multiset.map_nsmul, Multiset.prod_nsmul, add_sub_assoc], coeff_map] at b
  replace b : ‖σ (P.coeff l)‖ ≤ (house (s : K) + R) ^ k * Λ ^ l := by simpa [Nat.mod_add_div'] using b
  have : ((A / R) ^ #B) ^ (k / #B) * R ^ k ≤ R ^ #B * A ^ k := calc
    _ = R ^ (k % #B) * A ^ (#B * (k / #B)) := by
      rw [← pow_mul, div_pow, show R ^ k = R ^ (k % #B) * R ^ (#B * (k / #B)) by rw [← pow_add, Nat.mod_add_div]]; field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ R1 (k.mod_lt h.pos).le) (pow_le_pow_right₀ A1 (k.mul_div_le _)) (by positivity) (by positivity)
  grw [map_mul, norm_mul, map_pow, norm_pow, house_le_iff.1 h.house_le σ, b, mul_pow A, ← mul_assoc (R ^ #B), ← this,
    show house (s : K) + R = R * (1 + house (s : K) / R) by field_simp; ring, mul_pow]
  exact le_of_eq (by ring)

variable (K) in
theorem exists_small_over : ∃ C : ℝ, 1 ≤ C ∧ ∀ {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear]
    (F : RankTwoForms.Planes.Frame W Q) (e : K →+* Qbar) {M : ℝ}, 1 ≤ M → ∃ u : L.Map Unit Unit, Function.Bijective u ∧
      (∀ (p : Nat.Primes) (θ : ℝ), 0 < θ → C * M < (p : ℕ) →
        ∀ Z Z', distAt (θ • W.splitting.div p) (u.image Z) (u.image Z') ≤ distAt (θ • W.splitting.div p) Z Z') ∧
      ∀ {α : Type} (w) (S : Finset α) (s : α → 𝓞 K) (ψ : α → ℝ), Set.InjOn s S → (∀ t ∈ S, 0 ≤ ψ t) →
        Bdl (u.image (F.model w S (fun t => e (s t)) ψ)) ∧ ht (u.image (F.model w S (fun t => e (s t)) ψ)) ≤
          C * Q.scale * ∑ t ∈ S, ψ t * (M * ψ t + Real.log (2 + house (s t : K) ^ Module.finrank ℚ K / M)) := by
  obtain ⟨D, A, binomial⟩ := exists_binomial K
  have d0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  generalize Module.finrank ℚ K = d at *
  obtain ⟨C, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (10 * (D * 2 : ℝ) ^ d)).and (eventually_ge_atTop (2 * A.log + 1)))).exists
  refine ⟨C, c₁, fun {τ L _ W Q _} F e M one => ?_⟩
  obtain ⟨x, x1, rfl⟩ : ∃ x ≥ (1 : ℝ), x ^ d = M := ⟨_, Real.one_le_rpow one (by positivity), Real.rpow_inv_natCast_pow (by positivity) d0⟩
  obtain ⟨B, c, R, large, h⟩ := binomial ⌈x⌉₊ (by positivity)
  have top : 10 * ((D * ⌈x⌉₊) ^ d : ℕ) ≤ C * x ^ d := by
    push_cast; grw [← c₂, Nat.ceil_le_two_mul (by linarith), ← mul_assoc, mul_pow _ x, mul_assoc]
  generalize (D * ⌈x⌉₊) ^ d = Y at h top
  obtain ⟨j, unit⟩ := h.unit
  have ⟨R1, A1⟩ := And.intro h.one_le_radius h.one_le
  obtain ⟨inj, u, bij, eq, primes⟩ := Roots.exists_inverse F (r := fun a : 𝓞 K => e a) (c := e c) h.pos (by simpa using h.ne_zero)
    (fun a => map_isIntegral_int e a.isIntegral_coe) (pow_ne_zero j h.depth_pos.ne') 
    (by convert unit.imp (map_isIntegral_int e) (map_isIntegral_int e) using 2 <;> first | exact Subsingleton.elim _ _ | simp)
  refine ⟨u, bij, fun p θ θ0 big => primes p θ θ0 fun dvd => ?_, fun w S s ψ distinct z => ?_⟩
  · have : ((p : ℕ) : ℝ) ≤ Y := Nat.cast_le.2 (p.2.dvd_factorial.1 ((p.2.dvd_of_dvd_pow dvd).trans (Nat.lcmUpto_dvd_factorial Y)))
    linarith [Y.cast_nonneg (α := ℝ)]
  rw [eq, mul_sum]
  refine ⟨Roots.bundle_preimage₂ F F.bdl_monomialModel, (Roots.ht_preimage_model F inj w S ψ ((e.injective.comp RingOfIntegers.coe_injective).comp_injOn distinct)).trans
    (sum_le_sum fun t m => ?_)⟩
  have ⟨s0, ψ0, Q0⟩ := And.intro (house_nonneg (s t : K)) (And.intro (z t m) Q.scale_nonneg)
  refine (Roots.ht_preimage_kernel F e _ h.depth_pos (by positivity) (one_le_mul_of_one_le_of_one_le A1 (le_add_of_nonneg_right (by positivity))) ψ0
    (h.exists_jet e (s t))).trans ?_
  generalize house (s t : K) = y at s0
  have l₁ : Real.log Y.lcmUpto ≤ C * x ^ d := by
    grw [← top, ← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self (by positivity)]; gcongr; linarith [Real.log_le_self zero_le_four]
  have l₂ : Real.log 2 ≤ Real.log (2 + y ^ d / x ^ d) := by gcongr; simp; positivity
  have l₃ : Real.log (1 + y / R) ≤ Real.log (2 + y ^ d / x ^ d) := Real.log_le_log (by positivity) (by
    grw [← (Nat.le_ceil x).trans large, ← div_pow]
    obtain l | l := le_total (y / x) 1
    · linarith [show 0 ≤ (y / x) ^ d by positivity]
    · linarith [le_self_pow₀ l d0])
  have l₄ : Real.log (A * (1 + y / R)) ≤ C * Real.log (2 + y ^ d / x ^ d) := by
    rw [Real.log_mul (by positivity) (by positivity)]; nlinarith [Real.log_two_gt_d9, Real.log_nonneg A1]
  grw [l₁, l₄]; exact le_of_eq (by ring)

end Grand.Pencil
