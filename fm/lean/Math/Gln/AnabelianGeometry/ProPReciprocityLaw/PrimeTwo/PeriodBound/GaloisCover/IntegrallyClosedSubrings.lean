import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open Polynomial NNReal

variable {A B : Type} [CommRing A] [CommRing B] {S : Subring A}

theorem map_mem_of_isIntegral {R : Type} [CommRing R] [Algebra R B] (hS : IsIntegrallyClosedIn S A)
    (j : B →+* A) (le : ∀ r, j (algebraMap R B r) ∈ S) {f : B} (hf : IsIntegral R f) : j f ∈ S :=
  Subring.isIntegrallyClosedIn_iff.1 hS
    (hf.map_of_comp_eq ((j.comp (algebraMap R B)).codRestrict S le) j rfl)

theorem isIntegrallyClosedIn_integralClosure (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    IsIntegrallyClosedIn (integralClosure R A).toSubring A :=
  Subring.isIntegrallyClosedIn_iff.2 fun f hf => isIntegral_trans (A := integralClosure R A) f hf

theorem mem_of_monic_mem (hS : IsIntegrallyClosedIn S A) {J : Type} (t : Finset J) (c : J → A)
    (e : J → ℕ) {d : ℕ} (hc : ∀ i, c i ∈ S) (he : ∀ i ∈ t, e i ≤ d) {f : A}
    (hf : f ^ (d + 1) + ∑ i ∈ t, c i * f ^ e i ∈ S) : f ∈ S := by
  refine Subring.isIntegrallyClosedIn_iff.1 hS
    ⟨X ^ (d + 1) + (∑ i ∈ t, C ⟨c i, hc i⟩ * X ^ e i - C ⟨_, hf⟩), monic_X_pow_add ?_, ?_⟩
  · refine (degree_le_of_natDegree_le (n := d) ?_).trans_lt (by exact_mod_cast d.lt_succ_self)
    rw [natDegree_sub_C]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (he i hi)
  · simp only [eval₂_add, eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_X_pow, eval₂_C, ← add_sub_assoc]
    exact sub_self _

theorem aeval_mem_of_mul_mem (hS : IsIntegrallyClosedIn S A) {f : A} (q : ℤ[X])
    (h : aeval f q * f ∈ S) : aeval f q ∈ S := by
  have e := aeval_eq_sum_range (p := q) f
  generalize aeval f q = s at h e
  refine mem_of_monic_mem hS (.range (q.natDegree + 1)) (fun i => -(q.coeff i • (s * f) ^ i))
    (q.natDegree - ·) (fun i => neg_mem (zsmul_mem (pow_mem h i) _)) (fun _ _ => Nat.sub_le _ _) ?_
  convert zero_mem S
  rw [pow_succ, congrArg (s ^ q.natDegree * ·) e, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← pow_mul_pow_sub s (Finset.mem_range_succ_iff.1 hi)]
  simp only [zsmul_eq_mul]
  ring

variable (v : Valuation A ℝ≥0)

theorem isIntegrallyClosedIn_integer : IsIntegrallyClosedIn v.integer A :=
  Subring.isIntegrallyClosedIn_iff.2 fun _ => (Valuation.integer.integers v).mem_of_integral

theorem le_one_of_isIntegral {f : A} (hf : IsIntegral ℤ f) : v f ≤ 1 :=
  map_mem_of_isIntegral (isIntegrallyClosedIn_integer v) (.id A) (fun m => by simp) hf

theorem map_mul_lt_one {f f' : A} (h : v f < 1) (h' : v f' ≤ 1) : v (f * f') < 1 :=
  v.map_mul f f' ▸ mul_lt_one_of_lt_of_le h h'

theorem map_odd (two : v 2 < 1) {m : ℤ} (hm : Odd m) : v m = 1 := by
  obtain ⟨k, rfl⟩ := hm
  push_cast
  rw [add_comm, v.map_one_add_of_lt (map_mul_lt_one v two (intCast_mem v.integer k))]

def centre (le : ∀ f, v f ≤ 1) : Ideal A where
  carrier := {f | v f < 1}
  zero_mem' := by simp
  add_mem' := v.map_add_lt
  smul_mem' c f h := by simpa only [smul_eq_mul, mul_comm c] using! map_mul_lt_one v h (le c)

instance isPrime_valuation_centre (le : ∀ f, v f ≤ 1) : (centre v le).IsPrime where
  ne_top' := (Ideal.ne_top_iff_one _).2 v.map_one.not_lt
  mem_or_mem' {f f'} (h : v _ < 1) := (le f).lt_or_eq.imp_right fun e => by
    rwa [map_mul, e, one_mul] at h

variable (hS : IsIntegrallyClosedIn S A) (le : ∀ f ∈ S, v f ≤ 1) (two : v 2 < 1) (unit : IsUnit (2 : A))
  {I : Ideal A} (hI : ∀ f ∈ I, f ∈ S) {f : A} (alg : ∃ p : ℤ[X], p ≠ 0 ∧ aeval f p ∈ I) (hf : v f ≤ 1)
include hS le two unit hI alg hf

theorem exists_denominator : ∃ s ∈ S, v s = 1 ∧ s * f ∈ S := by
  by_contra! none
  have step (q : ℤ[X]) (h : aeval f q ∈ S) : aeval f q.divX ∈ S ∧ v (aeval f q.divX) < 1 ∧
      (q.coeff 0 : A) = aeval f q - aeval f q.divX * f := by
    have e : aeval f q.divX * f + q.coeff 0 = aeval f q := by
      simpa only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] using
        congrArg (aeval f) q.divX_mul_X_add
    have m : aeval f q.divX * f ∈ S := eq_sub_of_add_eq e ▸ sub_mem h (intCast_mem _ _)
    have m' := aeval_mem_of_mul_mem hS _ m
    exact ⟨m', (le _ m').lt_of_ne fun k => none _ m' k m, eq_sub_of_add_eq' e⟩
  have small (i : ℕ) (q : ℤ[X]) (h : aeval f q ∈ S) (lt : v (aeval f q) < 1) : v (q.coeff i) < 1 := by
    induction i generalizing q with
    | zero => exact (step q h).2.2 ▸ v.map_sub_lt lt (map_mul_lt_one v (step q h).2.1 hf)
    | succ i ih => simpa only [coeff_divX] using ih _ (step q h).1 (step q h).2.1
  obtain ⟨p, ne, mem⟩ := alg
  obtain ⟨k, q, odd, rfl⟩ := WfDvdMonoid.max_power_factor ne (prime_C_iff.2 Int.prime_two).irreducible
  rw [map_mul, map_pow, aeval_C, map_ofNat, I.unit_mul_mem_iff_mem (unit.pow k)] at mem
  obtain ⟨r, e⟩ : 2 ∣ aeval f q := unit.dvd
  have lt : v (aeval f q) < 1 :=
    e ▸ map_mul_lt_one v two (le r (hI r ((I.unit_mul_mem_iff_mem unit).1 (e ▸ mem))))
  exact odd ((C_dvd_iff_dvd_coeff _ _).2 fun i => ((Int.even_or_odd _).resolve_right fun h =>
    (small i q (hI _ mem) lt).ne (map_odd v two h)).two_dvd)

theorem map_sub_self_lt_one (σ : A →+* A) (inert : ∀ s ∈ S, v (σ s - s) < 1) : v (σ f - f) < 1 := by
  obtain ⟨s, hs, one, m⟩ := exists_denominator v hS le two unit hI alg hf
  have h := v.map_sub_lt (inert _ m) (map_mul_lt_one v (inert s hs) hf)
  rwa [show σ (s * f) - s * f - (σ s - s) * f = σ s * (σ f - f) by rw [map_mul]; ring, map_mul,
    v.map_eq_of_sub_lt (one ▸ inert s hs), one, one_mul] at h

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
