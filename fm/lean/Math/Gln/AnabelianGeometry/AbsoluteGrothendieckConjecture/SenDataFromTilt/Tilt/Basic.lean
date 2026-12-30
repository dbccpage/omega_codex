import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open Ideal Polynomial

noncomputable section

section Natural

variable (p : ℕ) [Fact p.Prime]

def modPRingMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ModP R p →+* ModP S p :=
  Ideal.quotientMap (span {(p : S)}) f (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

def preTiltMap {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] (f : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (modPRingMap p f)

end Natural

section OK

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

def unitBallSubring : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

end OK

section Basic

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem unitBallSubring_mem {x : K} : x ∈ unitBallSubring K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem unitBallSubring_norm_le (x : unitBallSubring K) : ‖(x : K)‖ ≤ 1 := x.2

theorem mem_span_pow_iff (hp0 : (p : K) ≠ 0) (n : ℕ) (x : unitBallSubring K) :
    x ∈ span {(p : unitBallSubring K)} ^ n ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (unitBallSubring_norm_le c)
  · intro h
    refine ⟨⟨(x : K) / (p : K) ^ n, ?_⟩, ?_⟩
    · rw [unitBallSubring_mem, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · apply Subtype.ext
      push_cast
      field_simp

theorem unitBallSubring_adic [CompleteSpace K] (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1) :
    ¬IsUnit (p : unitBallSubring K) ∧ IsAdicComplete (span {(p : unitBallSubring K)}) (unitBallSubring K) := by
  have hpK : (p : K) ≠ 0 := norm_pos_iff.mp hp0
  have hsm : ∀ (n : ℕ) (x y : unitBallSubring K), x ≡ y [SMOD (span {(p : unitBallSubring K)} ^ n •
      (⊤ : Submodule (unitBallSubring K) (unitBallSubring K)))] ↔ ‖(x : K) - y‖ ≤ ‖(p : K)‖ ^ n := by
    intro n x y
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
    rw [mem_span_pow_iff hpK]
    push_cast
    rfl
  refine ⟨?_, { haus' := ?_, prec' := ?_ }⟩
  · rintro ⟨u, hu⟩
    have h1 := congrArg (fun z : unitBallSubring K => ‖(z : K)‖) u.mul_inv
    simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one] at h1
    rw [hu] at h1
    have h2 : ‖((p : unitBallSubring K) : K)‖ = ‖(p : K)‖ := by simp
    rw [h2] at h1
    have h3 := unitBallSubring_norm_le (↑u⁻¹ : unitBallSubring K)
    have : ‖(p : K)‖ * ‖((↑u⁻¹ : unitBallSubring K) : K)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hp0.le h3) hp1
    linarith
  · intro x hx
    have hle : ∀ n, ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
      intro n
      have := (hsm n x 0).mp (hx n)
      simpa using this
    apply Subtype.ext
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
    have : ‖(x : K)‖ ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall hle)
    simpa using (norm_le_zero_iff.mp this)
  · intro f hf
    have hd : ∀ n, dist (f n : K) (f (n + 1) : K) ≤ 1 * ‖(p : K)‖ ^ n := by
      intro n
      rw [one_mul, dist_eq_norm]
      exact (hsm n _ _).mp (hf (Nat.le_succ n))
    have hcs := cauchySeq_of_le_geometric _ _ hp1 hd
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
    have hLn : ‖L‖ ≤ 1 := by
      have := (continuous_norm.tendsto L).comp hL
      exact le_of_tendsto this (Filter.Eventually.of_forall fun n => unitBallSubring_norm_le (f n))
    refine ⟨⟨L, hLn⟩, fun n => ?_⟩
    rw [hsm]
    have h1 : Filter.Tendsto (fun m => ‖(f n : K) - f m‖) Filter.atTop (nhds ‖(f n : K) - L‖) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).tendsto L).comp hL
    exact le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨n, fun m hm => (hsm n _ _).mp (hf hm)⟩)

theorem pow_prime_pow_eq_of_compatible_roots {r : ℕ → K} (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) : r n ^ p ^ n = r 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hr, ih]

theorem roots_norm {r : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) :
    ‖r n‖ ≤ 1 := by
  have : ‖r n‖ ^ p ^ n ≤ 1 := by rw [← norm_pow, pow_prime_pow_eq_of_compatible_roots hr]; exact h0
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).mp this

theorem norm_root_one {ζ : K} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this

theorem norm_one_sub_pow_le_norm_one_sub {ζ : K} (hζ : ‖ζ‖ ≤ 1) (j : ℕ) : ‖1 - ζ ^ j‖ ≤ ‖1 - ζ‖ := by
  have h : 1 - ζ ^ j = (∑ i ∈ Finset.range j, ζ ^ i) * (1 - ζ) := by
    have := geom_sum_mul ζ j
    linear_combination this
  rw [h, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hζ

theorem norm_prim_eq {ζ μ : K} (hζ : IsPrimitiveRoot ζ p) (hμ : IsPrimitiveRoot μ p) :
    ‖1 - μ‖ = ‖1 - ζ‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have n1 : ∀ {η : K}, IsPrimitiveRoot η p → ‖η‖ ≤ 1 := fun h =>
    (norm_root_one hp.out.ne_zero h.pow_eq_one).le
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨k, _, hk⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  apply le_antisymm
  · rw [← hi]; exact norm_one_sub_pow_le_norm_one_sub (n1 hζ) i
  · rw [← hk]; exact norm_one_sub_pow_le_norm_one_sub (n1 hμ) k

theorem norm_zeta1 {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = ‖(p : K)‖ := by
  have h1 : ((p : ℕ) : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    have := congrArg (Polynomial.eval (1 : K)) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  rw [h1, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖1 - ζ‖), Finset.prod_const,
    hζ.card_primitiveRoots, Nat.totient_prime hp.out, norm_sub_rev]
  intro μ hμ
  exact norm_prim_eq hζ ((mem_primitiveRoots hp.out.pos).mp hμ)

theorem norm_zeta2 {ζ₁ ζ₂ : K} (hζ : IsPrimitiveRoot ζ₁ p) (h2 : ζ₂ ^ p = ζ₁)
    (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1) : ‖ζ₂ - 1‖ ^ p = ‖ζ₁ - 1‖ := by
  classical
  have hpp := hp.out
  set a1 := ‖ζ₁ - 1‖ with ha1
  set a2 := ‖ζ₂ - 1‖ with ha2
  have hN1 := norm_zeta1 hζ
  have hp1' : 1 ≤ p - 1 := by have := hpp.two_le; omega
  have ha1pos : 0 < a1 := by
    rcases (norm_nonneg (ζ₁ - 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ‖(p : K)‖ = 0 := by rw [← hN1, ← h, zero_pow (by omega)]
      linarith
  have ha1lt : a1 < 1 := by
    by_contra hc
    push_neg at hc
    have : 1 ≤ a1 ^ (p - 1) := one_le_pow₀ hc
    linarith
  have hprod : ζ₁ - 1 = ∏ μ ∈ nthRootsFinset p (1 : K), (ζ₂ - μ) := by
    have := congrArg (Polynomial.eval ζ₂) (X_pow_sub_one_eq_prod hpp.pos hζ)
    rw [eval_sub, eval_pow, eval_X, eval_one, h2, eval_prod] at this
    simpa using this
  have hroot : ∀ μ ∈ nthRootsFinset p (1 : K), ‖1 - μ‖ ≤ a1 := by
    intro μ hμ
    have hμp : μ ^ p = 1 := (mem_nthRootsFinset hpp.pos 1).mp hμ
    have : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hμp
    rw [← hi, ha1, norm_sub_rev ζ₁ 1]
    exact norm_one_sub_pow_le_norm_one_sub (norm_root_one hpp.ne_zero hζ.pow_eq_one).le i
  have hcard : (nthRootsFinset p (1 : K)).card = p := hζ.card_nthRootsFinset
  have hlt : a1 < a2 := by
    by_contra hc
    push_neg at hc
    have hle : ∀ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ ≤ a1 := by
      intro μ hμ
      have : ζ₂ - μ = (ζ₂ - 1) + (1 - μ) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc (hroot μ hμ))
    have : a1 ≤ a1 ^ p := by
      calc a1 = ∏ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ := by rw [ha1, hprod, norm_prod]
        _ ≤ ∏ μ ∈ nthRootsFinset p (1 : K), a1 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
        _ = a1 ^ p := by rw [Finset.prod_const, hcard]
    have : a1 ^ p < a1 := pow_lt_self_of_lt_one₀ ha1pos ha1lt hpp.one_lt
    linarith
  have heq : ∀ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ = a2 := by
    intro μ hμ
    have : ζ₂ - μ = (ζ₂ - 1) + (1 - μ) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (ne_of_gt (lt_of_le_of_lt (hroot μ hμ) hlt)), max_eq_left (le_of_lt (lt_of_le_of_lt (hroot μ hμ) hlt))]
  rw [ha1, hprod, norm_prod, Finset.prod_congr rfl heq, Finset.prod_const, hcard]

def unitBallEndOfIsometry (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) : unitBallSubring K →+* unitBallSubring K :=
  ((σ : K →+* K).comp (unitBallSubring K).subtype).codRestrict (unitBallSubring K) fun x => by
    show ‖σ (x : K)‖ ≤ 1
    rw [hσ]; exact x.2

theorem unitBallEndOfIsometry_apply (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (x : unitBallSubring K) :
    ((unitBallEndOfIsometry σ hσ x : unitBallSubring K) : K) = σ x := rfl

variable [Fact ¬IsUnit (p : unitBallSubring K)] [IsAdicComplete (span {(p : unitBallSubring K)}) (unitBallSubring K)]

def untiltFrobRoot (n : ℕ) (x : PreTilt (unitBallSubring K) p) : unitBallSubring K :=
  (((_root_.frobeniusEquiv (PreTilt (unitBallSubring K) p) p).symm)^[n] x).untilt

theorem untiltFrobRoot_pow (n : ℕ) (x : PreTilt (unitBallSubring K) p) : untiltFrobRoot n x ^ p ^ n = x.untilt :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

theorem untiltFrobRoot_mk (n : ℕ) (x : PreTilt (unitBallSubring K) p) :
    Ideal.Quotient.mk _ (untiltFrobRoot n x) = PreTilt.coeff n x := by
  rw [untiltFrobRoot, PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

theorem untiltFrobRoot_succ_pow (n : ℕ) (x : PreTilt (unitBallSubring K) p) : untiltFrobRoot (n + 1) x ^ p = untiltFrobRoot n x := by
  have := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow
    (((_root_.frobeniusEquiv (PreTilt (unitBallSubring K) p) p).symm)^[n] x) 1
  rw [pow_one, Function.iterate_one] at this
  rw [untiltFrobRoot, untiltFrobRoot, Function.iterate_succ_apply']
  exact this

theorem untiltFrobRoot_mul (n : ℕ) (x y : PreTilt (unitBallSubring K) p) : untiltFrobRoot n (x * y) = untiltFrobRoot n x * untiltFrobRoot n y := by
  rw [untiltFrobRoot, untiltFrobRoot, untiltFrobRoot, iterate_map_mul, map_mul]

theorem preTilt_eq_zero_of_untilt_eq_zero {x : PreTilt (unitBallSubring K) p} (hx : x.untilt = 0) : x = 0 := by
  apply Perfection.ext
  intro n
  have h1 : untiltFrobRoot n x ^ p ^ n = 0 := by rw [untiltFrobRoot_pow, hx]
  have h2 : untiltFrobRoot n x = 0 := pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1
  have h3 := untiltFrobRoot_mk n x
  rw [h2, map_zero] at h3
  exact h3.symm

theorem preTilt_coe_untilt_ne_zero {x : PreTilt (unitBallSubring K) p} (hx : x ≠ 0) : (x.untilt : K) ≠ 0 := by
  intro h
  exact hx (preTilt_eq_zero_of_untilt_eq_zero (Subtype.ext h))

theorem preTilt_dvd_of_norm_untilt_le₂ {x y : PreTilt (unitBallSubring K) p} (hy : y ≠ 0)
    (hxy : ‖(x.untilt : K)‖ ≤ ‖(y.untilt : K)‖) : ∃ z, x = y * z := by
  have hpn : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hry : ∀ n, (untiltFrobRoot n y : K) ≠ 0 := by
    intro n h
    apply preTilt_coe_untilt_ne_zero hy
    rw [← untiltFrobRoot_pow n y, Subring.coe_pow, h, zero_pow (hpn n)]
  have hle : ∀ n, ‖(untiltFrobRoot n x : K)‖ ≤ ‖(untiltFrobRoot n y : K)‖ := by
    intro n
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (hpn n), ← norm_pow, ← norm_pow,
      ← Subring.coe_pow, ← Subring.coe_pow, untiltFrobRoot_pow, untiltFrobRoot_pow]
    exact hxy
  let q : ℕ → unitBallSubring K := fun n => ⟨(untiltFrobRoot n x : K) / (untiltFrobRoot n y : K), by
    rw [unitBallSubring_mem, norm_div]
    exact div_le_one_of_le₀ (hle n) (norm_nonneg _)⟩
  have hq : ∀ n, q (n + 1) ^ p = q n := by
    intro n
    apply Subtype.ext
    simp only [q, Subring.coe_pow, div_pow]
    rw [← Subring.coe_pow, ← Subring.coe_pow, untiltFrobRoot_succ_pow, untiltFrobRoot_succ_pow]
  let z : PreTilt (unitBallSubring K) p :=
    (⟨fun n => Ideal.Quotient.mk _ (q n), fun n => by rw [← map_pow, hq]⟩ :
      Perfection (ModP (unitBallSubring K) p) p)
  have hz : ∀ n, PreTilt.coeff n z = Ideal.Quotient.mk _ (q n) := fun n => rfl
  refine ⟨z, ?_⟩
  apply Perfection.ext
  intro n
  have : PreTilt.coeff n x = PreTilt.coeff n (y * z) := by
    rw [map_mul, hz, ← untiltFrobRoot_mk, ← untiltFrobRoot_mk, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [q, Subring.coe_mul]
    rw [mul_div_cancel₀ _ (hry n)]
  exact this

theorem preTilt_coeff_zero_eq_zero_iff (hp0 : (p : K) ≠ 0) (x : PreTilt (unitBallSubring K) p) :
    PreTilt.coeff 0 x = 0 ↔ ‖(x.untilt : K)‖ ≤ ‖(p : K)‖ := by
  rw [← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc, Subring.coe_mul, norm_mul]
    have : ((p : unitBallSubring K) : K) = (p : K) := by simp
    rw [this]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitBallSubring_norm_le c)
  · intro h
    refine ⟨⟨(x.untilt : K) / p, ?_⟩, ?_⟩
    · rw [unitBallSubring_mem, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    · apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_natCast]
      field_simp

theorem isDomain_preTilt_unitBallSubring : IsDomain (PreTilt (unitBallSubring K) p) := by
  have : Nontrivial (PreTilt (unitBallSubring K) p) := ⟨⟨0, 1, fun h => by
    have := congrArg (PreTilt.coeff 0) h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  have : NoZeroDivisors (PreTilt (unitBallSubring K) p) := ⟨fun {x y} h => by
    have h0 : (0 : PreTilt (unitBallSubring K) p).untilt = 0 := Perfection.teichmuller_zero
    have h1 : x.untilt * y.untilt = 0 := by rw [← map_mul, h, h0]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (preTilt_eq_zero_of_untilt_eq_zero h2)
    · exact Or.inr (preTilt_eq_zero_of_untilt_eq_zero h2)⟩
  exact NoZeroDivisors.to_isDomain _

def preTiltOfRootSystem (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    PreTilt (unitBallSubring K) p :=
  (⟨fun n => Ideal.Quotient.mk _ ⟨r n, roots_norm h0 hr n⟩, fun n => by
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      exact hr n⟩ : Perfection (ModP (unitBallSubring K) p) p)

theorem preTiltOfRootSystem_coeff (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) :
    PreTilt.coeff n (preTiltOfRootSystem r h0 hr) = Ideal.Quotient.mk _ ⟨r n, roots_norm h0 hr n⟩ := rfl

theorem preTiltOfRootSystem_untilt (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    (preTiltOfRootSystem r h0 hr).untilt = ⟨r 0, h0⟩ := by
  show Perfection.teichmuller p (span {(p : unitBallSubring K)}) (preTiltOfRootSystem r h0 hr) = _
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨⟨r n, roots_norm h0 hr n⟩, rfl, ?_⟩
  have : (⟨r n, roots_norm h0 hr n⟩ : unitBallSubring K) ^ p ^ n = ⟨r 0, h0⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    exact pow_prime_pow_eq_of_compatible_roots hr n
  rw [this]
  exact SModEq.refl _

theorem preTiltOfRootSystem_congr {r s : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n)
    (h0' : ‖s 0‖ ≤ 1) (hs : ∀ n, s (n + 1) ^ p = s n) (h : ∀ n, r n = s n) :
    preTiltOfRootSystem r h0 hr = preTiltOfRootSystem s h0' hs := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (preTiltOfRootSystem r h0 hr) = PreTilt.coeff n (preTiltOfRootSystem s h0' hs)
  rw [preTiltOfRootSystem_coeff, preTiltOfRootSystem_coeff]
  congr 2
  exact h n

theorem preTiltOfRootSystem_mul {r s : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n)
    (h0' : ‖s 0‖ ≤ 1) (hs : ∀ n, s (n + 1) ^ p = s n) (h0'' : ‖r 0 * s 0‖ ≤ 1)
    (hrs : ∀ n, (r (n + 1) * s (n + 1)) ^ p = r n * s n) :
    preTiltOfRootSystem (fun n => r n * s n) h0'' hrs = preTiltOfRootSystem r h0 hr * preTiltOfRootSystem s h0' hs := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (preTiltOfRootSystem (fun n => r n * s n) h0'' hrs) =
    PreTilt.coeff n (preTiltOfRootSystem r h0 hr * preTiltOfRootSystem s h0' hs)
  rw [map_mul, preTiltOfRootSystem_coeff, preTiltOfRootSystem_coeff, preTiltOfRootSystem_coeff, ← map_mul]
  rfl

theorem preTiltMap_flat (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1)
    (hr : ∀ n, r (n + 1) ^ p = r n) :
    preTiltMap p (unitBallEndOfIsometry σ hσ) (preTiltOfRootSystem r h0 hr) =
      preTiltOfRootSystem (fun n => σ (r n)) (by rw [hσ]; exact h0) (fun n => by rw [← map_pow, hr]) := by
  apply Perfection.ext
  intro n
  rfl

end Basic

section Nat

variable (p : ℕ) [Fact p.Prime]

theorem untilt_natural {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : R)}) R]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) (y : PreTilt R p) :
    (preTiltMap p f y).untilt = f y.untilt := by
  show Perfection.teichmuller p (span {(p : S)}) (preTiltMap p f y) = _
  apply Perfection.teichmuller_spec
  intro n
  obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  refine ⟨f z₀, ?_, ?_⟩
  · show Ideal.Quotient.mk _ (f z₀) = PreTilt.coeff n (preTiltMap p f y)
    show _ = modPRingMap p f (PreTilt.coeff n y)
    rw [← hz₀]
    rfl
  · have h := Perfection.teichmuller_sModEq (p := p) (I := span {(p : R)}) (x := y) (n := n)
      (y := z₀) hz₀
    have h' : y.untilt - z₀ ^ p ^ n ∈ span {(p : R)} ^ (n + 1) := by
      have := SModEq.sub_mem.mp h
      exact this
    rw [SModEq.sub_mem]
    have hm : f (y.untilt - z₀ ^ p ^ n) ∈ span {(p : S)} ^ (n + 1) := by
      have := Ideal.mem_map_of_mem f h'
      rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at this
    have : f z₀ ^ p ^ n - f y.untilt = -f (y.untilt - z₀ ^ p ^ n) := by
      rw [map_sub, map_pow]; ring
    rw [this]
    exact neg_mem hm

end Nat

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
