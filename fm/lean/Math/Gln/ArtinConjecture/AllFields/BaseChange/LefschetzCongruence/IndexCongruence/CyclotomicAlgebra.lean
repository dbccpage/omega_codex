import Mathlib
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Polynomial Finset

variable (p n : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R]

theorem exists_cyclotomic : ∃ (A : Type) (_ : CommRing A) (_ : IsDedekindDomain A) (ω : A), IsPrimitiveRoot ω (p ^ (n + 1)) ∧
    Prime (ω - 1) ∧ ∀ (R : Type) [CommRing R] (q : R), aeval q (cyclotomic (p ^ (n + 1)) ℤ) = 0 → ∃ φ : A →+* R, φ ω = q := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsCyclotomicExtension {p ^ (n + 1)} ℚ K :=
    ⟨CyclotomicField (p ^ (n + 1)) ℚ, inferInstance, inferInstance, CyclotomicField.isCyclotomicExtension _ ℚ⟩
  have h := IsCyclotomicExtension.zeta_spec (p ^ (n + 1)) ℚ K
  refine ⟨NumberField.RingOfIntegers K, inferInstance, inferInstance, h.toInteger, h.toInteger_isPrimitiveRoot,
    h.zeta_sub_one_prime, fun R _ q hq => ⟨(h.integralPowerBasis.lift q ?_).toRingHom, ?_⟩⟩
  · rw [h.integralPowerBasis_gen, ← NumberField.RingOfIntegers.minpoly_coe]
    rwa [cyclotomic_eq_minpoly h (NeZero.pos _)] at hq
  · exact (congrArg _ h.integralPowerBasis_gen.symm).trans (PowerBasis.lift_gen _ _ _)

variable {p n}

theorem exists_ann {q : R} (h : q ^ p ^ (n + 1) = 1) (x : R) : ∃ (S : Type) (_ : CommRing S) (φ : R →+* S),
    aeval (φ q) (cyclotomic (p ^ (n + 1)) ℤ) = 0 ∧ ∀ y, φ y = 0 ↔ y * (q ^ p ^ n - 1) * x = 0 := by
  obtain ⟨S, _, φ, hφ⟩ : ∃ (S : Type) (_ : CommRing S) (φ : R →+* S), ∀ y, φ y = 0 ↔ y * (q ^ p ^ n - 1) * x = 0 :=
    ⟨_, inferInstance, Ideal.Quotient.mk (Ideal.torsionOf R R ((q ^ p ^ n - 1) * x)), fun y => by
      simp [Ideal.Quotient.eq_zero_iff_mem, mul_assoc]⟩
  refine ⟨S, _, φ, (aeval_algHom_apply φ.toIntAlgHom _ _).trans ((hφ _).2 (mul_eq_zero_of_left ?_ _)), hφ⟩
  simpa [h] using congrArg (aeval q) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p n)

theorem dvd_sub_one_pow {q : R} (h : q ^ p ^ n = 1) : (p : R) ∣ (q - 1) ^ p ^ n := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (q - 1) 1 n
  rw [sub_add_cancel, h, one_pow] at hr
  exact ⟨-((q - 1) * r), by linear_combination -hr⟩

theorem dvd_sum_eval {q : R} (h : aeval q (cyclotomic (p ^ (n + 1)) ℤ) = 0) (f : R[X]) :
    (p : R) ^ (n + 1) ∣ ∑ i ∈ range (p ^ (n + 1)), f.eval (q ^ i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa [sum_add_distrib] using hf.add hg
  | monomial k b =>
    obtain ⟨A, _, _, ω, hω, -, hA⟩ := exists_cyclotomic p n
    obtain ⟨φ, rfl⟩ := hA R q h
    have : (p : A) ^ (n + 1) ∣ ∑ i ∈ range (p ^ (n + 1)), (ω ^ k) ^ i := by
      have := geom_sum_mul (ω ^ k) (p ^ (n + 1))
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rcases this with h | h <;> simp [h]
    simpa [mul_sum, pow_right_comm _ k] using (_root_.map_dvd φ this).mul_left b

variable (p n) in
theorem exists_groupRing (a : ℕ) : ∃ (R : Type) (_ : CommRing R) (q : R), q ^ p ^ (n + 1) = 1 ∧ (p : R) ^ a = 0 ∧
    ∀ c : ℕ → ℤ, (∑ i ∈ range (p ^ (n + 1)), c i * q ^ i) * (q ^ p ^ n - 1) = 0 → (p : ℤ) ^ a ∣ c 0 - c (p ^ n) := by
  have hq (i : ℕ) : (.single 1 1 : AddMonoidAlgebra (ZMod (p ^ a)) (ZMod (p ^ (n + 1)))) ^ i = .single i 1 := by simp
  refine ⟨AddMonoidAlgebra (ZMod (p ^ a)) (ZMod (p ^ (n + 1))), inferInstance, .single 1 1, ?_, ?_, fun c h => ?_⟩
  · rw [hq, ZMod.natCast_self]; rfl
  · rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ a)) _), ZMod.natCast_self, map_zero]
  simp only [hq, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at h
  generalize hs : ∑ i ∈ range (p ^ (n + 1)), AddMonoidAlgebra.single (i : ZMod (p ^ (n + 1))) (c i : ZMod (p ^ a)) = s at h
  have key (j : ℕ) (hj : j < p ^ (n + 1)) : s.coeff j = c j := by
    rw [← hs, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', sum_eq_single_of_mem j (mem_range.2 hj)]
    · simp
    · intro i hi h
      simp [Finsupp.single_apply, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (mem_range.1 hi), h]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← key 0 (NeZero.pos _),
    ← key _ (Nat.pow_lt_pow_succ hp.out.one_lt)]
  simpa [mul_sub] using congrArg (·.coeff ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) h

variable (p n) in
theorem exists_order (a : ℕ) : ∃ M : ℕ, ∀ (k : ℤ) (g : ℤ[X]),
    (X - 1 : ℤ[X]) ^ M ∣ C k * (X ^ p ^ n - 1) - (X ^ p ^ (n + 1) - 1) * g → (p : ℤ) ^ a ∣ k := by
  obtain ⟨R, _, q, hq, ha, hc⟩ := exists_groupRing p n a
  have := pow_dvd_pow_of_dvd (dvd_sub_one_pow hq) a
  rw [ha, zero_dvd_iff, ← pow_mul] at this
  refine ⟨p ^ (n + 1) * a, fun k g h => ?_⟩
  simpa [hp.out.ne_zero] using hc (fun i => if i = 0 then k else 0) (by
    simpa [this, hq, hp.out.pos] using _root_.map_dvd (aeval q) h)

theorem dvd_of_forall_map {A : Type} [CommRing A] [IsDedekindDomain A] {π b x : A} (hπ : Prime π) {k : ℕ} (hb : b ∣ π ^ k)
    (H : ∀ j : ℕ, ∃ (R : Type) (_ : CommRing R) (φ : A →+* R), IsNilpotent (φ π) ∧ φ π ^ j ≠ 0 ∧ φ b ∣ φ x) : b ∣ x := by
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hπ k).1 hb
  suffices ∀ j, π ^ j ∣ b → π ^ j ∣ x from hi.dvd.trans (this i hi.symm.dvd)
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨y, rfl⟩ := ih ((pow_dvd_pow _ j.le_succ).trans hj)
    rw [pow_succ]
    refine mul_dvd_mul_left _ (by_contra fun hy => ?_)
    obtain ⟨u, _, hv, e⟩ := (((Ideal.span_singleton_prime hπ.ne_zero).2 hπ).isMaximal (by simpa using hπ.ne_zero)).exists_inv
      (mt Ideal.mem_span_singleton.1 hy)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 hv
    obtain ⟨R, _, φ, h₁, h₂, h₃⟩ := H j
    obtain ⟨z, hz⟩ := (_root_.map_dvd φ hj).trans h₃
    replace e := congrArg φ e
    simp only [map_mul, map_pow, map_add, map_one] at e hz
    refine h₂ (((Commute.all _ (φ v + φ u * z)).isNilpotent_mul_right h₁).isUnit_one_sub.mul_left_eq_zero.1 ?_)
    linear_combination φ u * hz - φ π ^ j * e

theorem half_sq_dvd [IsDomain R] {ω : R} {m : ℕ} (hm : Odd m) (h : IsPrimitiveRoot ω m) :
    (∏ j ∈ range (m / 2), (ω ^ (j + 1) - 1)) ^ 2 ∣ (m : R) := by
  obtain ⟨k, rfl⟩ := hm
  rw [Nat.cast_add_one, ← h.prod_pow_sub_one_eq_order, show (2 * k + 1) / 2 = k by omega, two_mul, prod_range_add, sq]
  refine (mul_dvd_mul_left _ ?_).mul_left _
  rw [← prod_range_reflect]
  refine prod_dvd_prod_of_dvd _ _ fun j hj => ⟨-ω ^ (k + j + 1), ?_⟩
  have : ω ^ (k - 1 - j + 1) * ω ^ (k + j + 1) = 1 := by
    rw [← pow_add, ← h.pow_eq_one]; congr 1; rw [mem_range] at hj; omega
  linear_combination this

theorem congr_int (h2 : p ≠ 2) (c : ℕ → ℤ) (H : ∀ a : ℕ, ∃ (R : Type) (_ : CommRing R) (q : R), IsNilpotent (q - 1) ∧
    aeval q (cyclotomic (p ^ (n + 1)) ℤ) = 0 ∧ (p : R) ^ a ≠ 0 ∧ (p : R) ^ (n + 1) ∣
      (∏ j ∈ range (p ^ (n + 1) / 2), (q ^ (j + 1) - 1)) * (q ^ p ^ n - 1) * ∑ i ∈ range (p ^ (n + 1)), c i * q ^ i) :
    (p : ℤ) ^ (n / 2) ∣ c 0 - c (p ^ n) := by
  obtain ⟨A, _, _, ω, hω, hπ, hA⟩ := exists_cyclotomic p n
  have hu : (ω ^ p ^ n - 1) ^ 2 ∣ (p : A) := by
    obtain ⟨z, -, hz⟩ := (hω.pow (NeZero.pos _) (pow_succ p n)).self_sub_one_pow_dvd_order (hp.out.two_le.lt_of_ne' h2)
    exact Dvd.intro_left _ hz.symm
  have hpπ := dvd_sub_one_pow hω.pow_eq_one
  have h0 : (p : A) ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hπ.ne_zero) hpπ
  have h₁ : (p : A) ^ (n + 1) ∣
      (∏ j ∈ range (p ^ (n + 1) / 2), (ω ^ (j + 1) - 1)) * (ω ^ p ^ n - 1) * ∑ i ∈ range (p ^ (n + 1)), c i * ω ^ i := by
    refine dvd_of_forall_map hπ ((pow_dvd_pow_of_dvd hpπ _).trans (pow_mul _ _ _).symm.dvd) fun j => ?_
    obtain ⟨R, _, q, h₁, h₂, h₃, h₄⟩ := H j
    obtain ⟨φ, rfl⟩ := hA R q h₂
    refine ⟨R, _, φ, by simpa using h₁, ne_zero_of_dvd_ne_zero h₃ (pow_dvd_pow_of_dvd ?_ _), by simpa using h₄⟩
    simpa using _root_.map_dvd φ (((sub_one_dvd_pow_sub_one _ _).pow two_ne_zero).trans hu)
  have h₂ : (p : A) ^ (n / 2) ∣ ∑ i ∈ range (p ^ (n + 1)), c i * ω ^ i := by
    replace h₁ := pow_dvd_pow_of_dvd h₁ 2
    rw [mul_pow, mul_pow] at h₁
    replace h₁ := h₁.trans (mul_dvd_mul_right (mul_dvd_mul (half_sq_dvd (hp.out.odd_of_ne_two h2).pow hω) hu) _)
    rw [Nat.cast_pow, sq, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ h0), pow_succ', mul_dvd_mul_iff_left h0] at h₁
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero, ← pow_mul]
    exact (pow_dvd_pow _ (by omega)).trans h₁
  obtain ⟨R, _, q, hq, ha, hc⟩ := exists_groupRing p n (n / 2)
  obtain ⟨S, _, ψ, h, hψ⟩ := exists_ann hq 1
  obtain ⟨φ, hφ⟩ := hA S _ h
  have : (p : S) ^ (n / 2) = 0 := by simpa using congrArg ψ ha
  simp only [mul_one] at hψ
  exact hc c ((hψ _).1 (by simpa [hφ, this] using _root_.map_dvd φ h₂))

theorem congr_padic (h2 : p ≠ 2) (c : ℕ → ℤ_[p]) (d : ℕ)
    (H : ∀ a : ℕ, ∃ (R : Type) (_ : CommRing R) (ι : ℤ_[p] →+* R) (q : R) (f : R[X]), IsNilpotent (q - 1) ∧ q ^ p ^ (n + 1) = 1 ∧
      (p : R) ^ a * (q ^ p ^ n - 1) ≠ 0 ∧ ∀ i < p ^ (n + 1),
        (f.eval (q ^ i) - (∏ j ∈ range (p ^ (n + 1) / 2), (q ^ (j + 1) - 1)) * (q ^ p ^ n - 1) * ι (c i)) * p ^ d = 0) :
    (p : ℤ_[p]) ^ (n / 2) ∣ c 0 - c (p ^ n) := by
  have (i : ℕ) : ∃ k : ℤ, (p : ℤ_[p]) ^ (n + 1) ∣ c i - k :=
    ⟨(c i).appr (n + 1), by simpa using Ideal.mem_span_singleton.1 ((c i).appr_spec (n + 1))⟩
  choose k hk using this
  suffices (p : ℤ) ^ (n / 2) ∣ k 0 - k (p ^ n) by
    have h : (p : ℤ_[p]) ^ (n / 2) ∣ k 0 - k (p ^ n) := by simpa using _root_.map_dvd (Int.castRingHom ℤ_[p]) this
    exact (h.add ((pow_dvd_pow _ (by omega)).trans ((hk 0).sub (hk (p ^ n))))).trans (Eq.dvd (by ring))
  refine congr_int h2 k fun a => ?_
  obtain ⟨R, _, ι, q, f, h₁, h₂, h₃, h₄⟩ := H (a + d)
  obtain ⟨S, _, ψ, h, hψ⟩ := exists_ann h₂ (p ^ d)
  refine ⟨S, _, ψ q, by simpa using h₁.map ψ, h, fun h0 => h₃ ?_, ?_⟩
  · linear_combination (hψ (p ^ a)).1 (by simpa using h0)
  rw [← dvd_sub_right (dvd_sum_eval h (f.map ψ * X)), mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  have := (hψ _).2 ((mul_right_comm _ _ _).trans (mul_eq_zero_of_left (h₄ i (mem_range.1 hi)) _))
  rw [map_sub, sub_eq_zero, ← eval_map_apply] at this
  simp only [map_mul, map_pow, map_sub, map_one, map_prod] at this
  rw [eval_mul, eval_X, this, mul_assoc, ← mul_sub, ← sub_mul]
  exact (Dvd.dvd.mul_right (by simpa using _root_.map_dvd (ψ.comp ι) (hk i)) _).mul_left _

open TensorProduct in
theorem one_tmul_ne_zero {M : Type} [AddCommGroup M] {x : M} (h : ∀ k : ℤ, k • x = 0 → (p : ℤ) ∣ k) :
    (1 : ℤ_[p]) ⊗ₜ[ℤ] x ≠ 0 := by
  let f := zmultiplesHom M x
  let g : ℤ ⧸ f.ker →+ ZMod p := QuotientAddGroup.lift _ (Int.castAddHom _) fun k hk =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h k hk)
  intro h0
  have := @Module.Flat.lTensor_preserves_injective_linearMap ℤ ℤ_[p] _ _ _ _ _ _ _ _ _ _ (QuotientAddGroup.kerLift f).toIntLinearMap
    (QuotientAddGroup.kerLift_injective f) (1 ⊗ₜ QuotientAddGroup.mk 1) 0 (by simpa [f] using h0)
  have hg : g (QuotientAddGroup.mk 1) = 1 := Int.cast_one (R := ZMod p)
  simpa [hg] using congrArg (LinearMap.mul' ℤ (ZMod p) ∘ₗ TensorProduct.map PadicInt.toZMod.toAddMonoidHom.toIntLinearMap
    g.toIntLinearMap) this

end ArtinAllFields.ComplexKTheory.IndexCongruence
