import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Roots

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness
open AddMonoidAlgebra

variable {R : Type} [CommRing R] {ℓ : ℕ} {ϖ : R}

structure IsPreperfectoid (ℓ : ℕ) (ϖ : R) : Prop where
  prime : ℓ.Prime
  pow_eq : ϖ ^ ℓ = ℓ
  regular : ∀ a, ϖ * a = 0 → a = 0
  surjective : ∀ a : R, ∃ b, (ℓ : R) ∣ a - b ^ ℓ
  injective : ∀ a : R, (ℓ : R) ∣ a ^ ℓ → ϖ ∣ a

theorem cancel_pow {π : R} (h : ∀ a, π * a = 0 → a = 0) (n : ℕ) {a b : R} (hab : π ^ n * a = π ^ n * b) :
    a = b :=
  (IsLeftRegular.pow n fun a b hab => sub_eq_zero.1 (h _ (by rw [mul_sub]; exact sub_eq_zero.2 hab))) hab

theorem dvd_add_pow_sub (hℓ : ℓ.Prime) (a b : R) : (ℓ : R) ∣ (a + b) ^ ℓ - (a ^ ℓ + b ^ ℓ) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hℓ a b
  exact ⟨a * b * r, by rw [hr]; ring⟩

variable (R) in
def frobeniusMod (hℓ : ℓ.Prime) : R →+* R ⧸ Ideal.span {(ℓ : R)} where
  toFun a := Ideal.Quotient.mk _ (a ^ ℓ)
  map_one' := by simp
  map_zero' := by simp [hℓ.ne_zero]
  map_mul' a b := by simp [mul_pow]
  map_add' a b := by
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact dvd_add_pow_sub hℓ a b

theorem frobeniusMod_apply (hℓ : ℓ.Prime) (a : R) :
    frobeniusMod R hℓ a = Ideal.Quotient.mk _ (a ^ ℓ) := rfl

theorem dvd_sum_pow_sub (hℓ : ℓ.Prime) {ι : Type} (s : Finset ι) (a : ι → R) :
    (ℓ : R) ∣ (∑ i ∈ s, a i) ^ ℓ - ∑ i ∈ s, a i ^ ℓ := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_sum]
  exact map_sum (frobeniusMod R hℓ) a s

theorem dvd_sub_pow (hℓ : ℓ.Prime) {a b : R} (h : (ℓ : R) ∣ a ^ ℓ - b ^ ℓ) : (ℓ : R) ∣ (a - b) ^ ℓ := by
  convert h.sub (dvd_add_pow_sub hℓ (a - b) b) using 1
  rw [sub_add_cancel]; ring

theorem IsPreperfectoid.mem_iff_pow_mem (h : IsPreperfectoid ℓ ϖ) {I J : Ideal R} (hI : ϖ ∈ I)
    (hJ : (ℓ : R) ∈ J) (hIJ : I.map (frobeniusMod R h.prime) = J.map (Ideal.Quotient.mk _)) (a : R) :
    a ∈ I ↔ a ^ ℓ ∈ J := by
  have hs : Function.Surjective (frobeniusMod R h.prime) := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := h.surjective x
    exact ⟨b, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hb)).symm⟩
  rw [← Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 hJ), ← hIJ,
    ← frobeniusMod_apply h.prime, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hs, sup_eq_left.2]
  intro x hx
  exact I.mem_of_dvd (h.injective x (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx))) hI

theorem HasAllRoots.isPreperfectoid [HasAllRoots R] (hℓ : ℓ.Prime) (h : ϖ ^ ℓ = ℓ) :
    IsPreperfectoid ℓ ϖ where
  prime := hℓ
  pow_eq := h
  regular a ha := (mul_eq_zero.1 ha).resolve_left fun h₀ => hℓ.ne_zero <| by
    rwa [h₀, zero_pow hℓ.ne_zero, eq_comm, Nat.cast_eq_zero] at h
  surjective a := (HasAllRoots.exists_root a ℓ hℓ.pos).imp fun b hb => by simp [hb]
  injective a ha := by
    have := HasAllRoots.isIntegrallyClosed (B := R)
    rwa [← h, IsIntegrallyClosed.pow_dvd_pow_iff hℓ.ne_zero] at ha

theorem HasAllRoots.exists_powers [HasAllRoots R] (b : R) :
    ∃ F : Multiplicative ℚ≥0 →* R, F (.ofAdd 1) = b := by
  choose root hroot using fun (n : ℕ) (b : R) => HasAllRoots.exists_root b (n + 1) n.succ_pos
  let c : ℕ → R := fun n => Nat.rec b root n
  have key : ∀ (q : ℚ≥0) (m k : ℕ), (k : ℚ≥0) = q * m.factorial →
      ∀ᶠ n : ℕ in .atTop, ∃ j : ℕ, (j : ℚ≥0) = q * n.factorial ∧ c m ^ k = c n ^ j := by
    refine fun q m k hk => Filter.eventually_atTop.2 ⟨m, Nat.le_induction ⟨k, hk, rfl⟩ ?_⟩
    rintro n - ⟨j, hj, e⟩
    refine ⟨(n + 1) * j, by push_cast [Nat.factorial_succ, hj]; ring, ?_⟩
    rw [e, pow_mul]
    exact congrArg (· ^ j) (hroot n (c n)).symm
  have : ∀ q : ℚ≥0, ∃ y, ∀ᶠ n : ℕ in .atTop, ∃ j : ℕ, (j : ℚ≥0) = q * n.factorial ∧ y = c n ^ j := by
    intro q
    obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos le_rfl
    exact ⟨_, key q q.den (q.num * k) (by rw [hk]; push_cast; rw [← mul_assoc, q.mul_den_eq_num])⟩
  choose F hF using this
  have unique : ∀ q y, (∀ᶠ n : ℕ in .atTop, ∃ j : ℕ, (j : ℚ≥0) = q * n.factorial ∧ y = c n ^ j) →
      F q = y := fun q y hy => by
    obtain ⟨n, ⟨j, hj, e⟩, j', hj', e'⟩ := ((hF q).and hy).exists
    rw [e, e', Nat.cast_injective (hj.trans hj'.symm)]
  refine ⟨⟨⟨fun q => F q.toAdd, unique _ _ (.of_forall fun n => ⟨0, by simp⟩)⟩, fun q q' => unique _ _ ?_⟩,
    (unique _ _ (key 1 0 1 (by simp))).trans (pow_one _)⟩
  filter_upwards [hF q.toAdd, hF q'.toAdd] with n ⟨j, hj, e⟩ ⟨j', hj', e'⟩
  exact ⟨j + j', by simp [hj, hj', add_mul], by rw [pow_add, ← e, ← e']⟩

def monomials {σ : Type} (F : σ → Multiplicative ℚ≥0 →* R) : Multiplicative (σ →₀ ℚ≥0) →* R where
  toFun α := α.toAdd.prod fun i a => F i (.ofAdd a)
  map_one' := by simp
  map_mul' α β := Finsupp.prod_add_index' (by simp) (by simp)

@[simp] theorem monomials_single {σ : Type} (F : σ → Multiplicative ℚ≥0 →* R) (i : σ) (a : ℚ≥0) :
    monomials F (.ofAdd (.single i a)) = F i (.ofAdd a) :=
  Finsupp.prod_single_index (h := fun i a => F i (.ofAdd a)) (map_one _)

section monoid
variable {M : Type} [AddCommMonoid M]

theorem coeff_algebraMap_mul (r : R) (c : R[M]) (m : M) :
    (algebraMap R R[M] r * c).coeff m = r * c.coeff m := by
  rw [← Algebra.smul_def]; rfl

theorem mem_map_iff_coeff {I : Ideal R} {c : R[M]} :
    c ∈ I.map (algebraMap R R[M]) ↔ ∀ m, c.coeff m ∈ I := by
  constructor
  · intro h m
    have : I.map (algebraMap R R[M]) ≤ RingHom.ker (mapRingHom M (Ideal.Quotient.mk I)) :=
      Ideal.map_le_iff_le_comap.2 fun r hr => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hr]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_mapRingHom, RingHom.mem_ker.1 (this h)]
    rfl
  · intro h
    rw [← sum_coeff_single c]
    refine Ideal.sum_mem _ fun m _ => ?_
    simpa using Ideal.mul_mem_right (single m 1) _ (Ideal.mem_map_of_mem (algebraMap R R[M]) (h m))

theorem algebraMap_dvd_iff {r : R} {c : R[M]} : algebraMap R R[M] r ∣ c ↔ ∀ m, r ∣ c.coeff m := by
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] using
    mem_map_iff_coeff (I := .span {r}) (c := c)

theorem IsPreperfectoid.addMonoidAlgebra [Module ℚ≥0 M] (h : IsPreperfectoid ℓ ϖ) :
    IsPreperfectoid ℓ (algebraMap R R[M] ϖ) := by
  classical
  have h₀ : (ℓ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 h.prime.ne_zero
  refine ⟨h.prime, by rw [← map_pow, h.pow_eq, map_natCast], fun a ha => ?_, fun a => ?_, fun a ha => ?_⟩
  · ext m
    exact h.regular _ (by rw [← coeff_algebraMap_mul, ha]; rfl)
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp [h.prime.ne_zero]⟩
    | add a a' ha ha' =>
      obtain ⟨b, hb⟩ := ha
      obtain ⟨b', hb'⟩ := ha'
      exact ⟨b + b', by convert (hb.add hb').sub (dvd_add_pow_sub h.prime b b') using 1; ring⟩
    | single m r =>
      obtain ⟨b, c, hb⟩ := h.surjective r
      refine ⟨single ((ℓ : ℚ≥0)⁻¹ • m) b, single m c, ?_⟩
      rw [single_pow, ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_inv_smul₀ h₀, ← single_sub, hb, natCast_def,
        single_mul_single, zero_add]
  · refine algebraMap_dvd_iff.2 fun m => h.injective _ ?_
    have := dvd_sum_pow_sub h.prime a.coeff.support fun m => single m (a.coeff m)
    rw [show ∑ m ∈ a.coeff.support, single m (a.coeff m) = a from sum_coeff_single a, dvd_sub_right ha,
      ← map_natCast (algebraMap R R[M]), algebraMap_dvd_iff] at this
    have e : ∀ m' : M, ℓ • m' = ℓ • m ↔ m' = m := fun m' => by
      rw [← Nat.cast_smul_eq_nsmul ℚ≥0, ← Nat.cast_smul_eq_nsmul ℚ≥0]
      exact h₀.isUnit.smul_left_cancel
    by_cases hm : a.coeff m = 0
    · simp [hm, h.prime.ne_zero]
    · simpa [single_pow, Finsupp.single_apply, e, hm] using this (ℓ • m)

end monoid

theorem mem_map_of_monic_mul_mem {F : Polynomial R} (hF : F.Monic) {I : Ideal R} {c : R[ℚ≥0]}
    (h : Polynomial.aeval (single 1 1 : R[ℚ≥0]) F * c ∈ I.map (algebraMap R R[ℚ≥0])) :
    c ∈ I.map (algebraMap R R[ℚ≥0]) := by
  rw [mem_map_iff_coeff] at h ⊢
  by_contra! hc
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {m | c.coeff m ∉ I} id
    (c.coeff.support.finite_toSet.subset fun m hm =>
      Finsupp.mem_support_iff.2 fun h₀ => hm (h₀ ▸ I.zero_mem)) hc
  have e : ∀ k j : ℕ, (F.coeff k • (single 1 1 : R[ℚ≥0]) ^ k * c).coeff ((k + j : ℕ) + m) =
      F.coeff k * c.coeff (j + m) := fun k j => by
    simp [single_pow, add_assoc]
  have := h (F.natDegree + m)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_range_succ, Ideal.add_mem_iff_right] at this
  · have e₀ := e F.natDegree 0
    rw [add_zero] at e₀
    rw [e₀] at this
    exact hm (by simpa [hF.coeff_natDegree] using this)
  · refine Ideal.sum_mem _ fun k hk => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hk)
    rw [hj, add_assoc, e]
    refine I.mul_mem_left _ (not_not.1 fun h => ?_)
    simpa using hmax _ h

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness
