import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters

noncomputable section
namespace ArtinAllFieldsProofs.LubinTateCrystallineCharacter
open PadicHodge Polynomial ArtinAllFieldsProofs.CrystallinePath

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_add_lt_one_of_lt_one₃ {a b : Qp p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_sub_lt_one_of_lt_one {a b : Qp p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]; exact norm_add_lt_one_of_lt_one₃ ha (by rwa [norm_neg])

theorem norm_sub_lt_one_trans₄ {a b c : Qp p} (h : ‖a - b‖ < 1) (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  rw [← sub_add_sub_cancel a b c]; exact norm_add_lt_one_of_lt_one₃ h h'

theorem norm_mul_lt_one_of_le_of_lt₂ {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hb

theorem int_le (k : ℤ) : ‖(k : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ k

theorem nat_le (k : ℕ) : ‖(k : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ k

variable (p) in
def ball : Subring (Qp p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  neg_mem' {a} ha := by
    show ‖-a‖ ≤ 1
    rwa [norm_neg]

theorem norm_add_pow_sub_pow_add_pow_lt_one {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(x + y) ^ p - (x ^ p + y ^ p)‖ < 1 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨x, hx⟩ : ball p) ⟨y, hy⟩
  have e : (x + y) ^ p = x ^ p + y ^ p + (p : Qp p) * x * y * r.1 := congrArg Subtype.val hr
  rw [e, add_sub_cancel_left, show (p : Qp p) * x * y * r.1 = (x * y * r.1) * p by ring]
  exact norm_mul_lt_one_of_le_of_lt₂ ((ball p).mul_mem ((ball p).mul_mem hx hy) r.2) PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃

theorem norm_pow_sub_pow_lt_one₂ {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + y * (x ^ n - y ^ n) by ring]
    exact norm_add_lt_one_of_lt_one₃ (norm_mul_lt_one_of_le_of_lt₂ ((ball p).pow_mem hx n) h) (norm_mul_lt_one_of_le_of_lt₂ hy ih)

theorem n_pos : 0 < p ^ 2 - 1 := by
  have := hp.out.two_le
  have : p * 2 ≤ p * p := Nat.mul_le_mul_left p this
  rw [sq]; omega

theorem n_eq : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1

theorem root_norm {η : Qp p} {d : ℕ} (d0 : 0 < d) (h : η ^ d = 1) : ‖η‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) d0.ne').1 (by rw [← norm_pow, h, norm_one])

theorem root_sep {η η' : Qp p} {d : ℕ} (d0 : 0 < d) (hd : ‖(d : Qp p)‖ = 1) (h : η ^ d = 1) (h' : η' ^ d = 1)
    (e : ‖η - η'‖ < 1) : η = η' := by
  have n1 := root_norm d0 h'
  have z : η' ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  set u := η / η' with hu
  have u1 : ‖u - 1‖ < 1 := by rw [hu, div_sub_one z, norm_div, n1, div_one]; exact e
  have ud : u ^ d = 1 := by rw [hu, div_pow, h, h', div_one]
  have un : ‖u‖ ≤ 1 := (root_norm d0 ud).le
  have S : (u - 1) * ∑ i ∈ Finset.range d, u ^ i = 0 := by rw [mul_geom_sum, ud, sub_self]
  rcases mul_eq_zero.1 S with h0 | h0
  · rw [← div_eq_one_iff_eq z]; exact sub_eq_zero.1 h0
  · exfalso
    have : ‖∑ i ∈ Finset.range d, (u ^ i - 1)‖ < 1 :=
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (u - 1))
        fun i _ => PeriodModule.IntegralUnitCharacter.nrm_pow un i).trans_lt u1
    rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_range, zero_sub, norm_neg, nsmul_one, hd] at this
    exact lt_irrefl _ this

theorem norm_one_of_near {a b : Qp p} (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (by rw [hb]; exact h.ne)
  rwa [sub_add_cancel, hb, max_eq_right h.le] at this

theorem n_unit : ‖((p ^ 2 - 1 : ℕ) : Qp p)‖ = 1 := by
  refine (norm_one_of_near (b := (-1 : Qp p)) (by simp) ?_)
  have : ((p ^ 2 - 1 : ℕ) : Qp p) - (-1) = (p : Qp p) * p := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]; push_cast; ring
  rw [this]
  exact norm_mul_lt_one_of_le_of_lt₂ (nat_le p) PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃

variable (p) in
theorem ex_zeta : ∃ ζ : Qp p, IsPrimitiveRoot ζ (p ^ 2 - 1) := by
  have : NeZero ((p ^ 2 - 1 : ℕ) : Qp p) := ⟨norm_ne_zero_iff.1 (by rw [n_unit]; exact one_ne_zero)⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

variable (p) in
def zt : Qp p := (ex_zeta p).choose

theorem isPrimitiveRoot_zeta₂ : IsPrimitiveRoot (zt p) (p ^ 2 - 1) := (ex_zeta p).choose_spec

theorem norm_zeta_eq_one₂ : ‖zt p‖ = 1 := root_norm n_pos isPrimitiveRoot_zeta₂.pow_eq_one

theorem zeta_ne_zero₃ : zt p ≠ 0 := isPrimitiveRoot_zeta₂.ne_zero n_pos.ne'

theorem zeta_pow_prime_sq : zt p ^ p ^ 2 = zt p := by
  rw [show p ^ 2 = (p ^ 2 - 1) + 1 by have := @n_pos p _; omega, pow_succ, isPrimitiveRoot_zeta₂.pow_eq_one, one_mul]

theorem mu_sep {η η' : Qp p} (h : η ^ (p ^ 2 - 1) = 1) (h' : η' ^ (p ^ 2 - 1) = 1) (e : ‖η - η'‖ < 1) : η = η' :=
  root_sep n_pos n_unit h h' e

theorem near_root {x ξ : Qp p} {d : ℕ} (d0 : 0 < d) (hξ : IsPrimitiveRoot ξ d) (h : ‖x ^ d - 1‖ < 1) :
    ∃ η, η ^ d = 1 ∧ ‖x - η‖ < 1 := by
  by_contra hn
  push Not at hn
  have e := congrArg (Polynomial.eval x) (X_pow_sub_one_eq_prod d0 hξ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at e
  rw [e, norm_prod] at h
  exact not_le.2 h (Finset.one_le_prod₀ fun η hη => hn η ((mem_nthRootsFinset d0 1).1 hη))

theorem near_int {x : Qp p} (h1 : ‖x‖ ≤ 1) (h : ‖x ^ p - x‖ < 1) : ∃ k : ℕ, ‖x - k‖ < 1 := by
  classical
  rcases h1.lt_or_eq with l | n1
  · exact ⟨0, by simpa using l⟩
  have d0 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hx : ‖x ^ (p - 1) - 1‖ < 1 := by
    have : x ^ p - x = x * (x ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rwa [this, norm_mul, n1, one_mul] at h
  have pr : IsPrimitiveRoot (zt p ^ (p + 1)) (p - 1) := isPrimitiveRoot_zeta₂.pow n_pos n_eq
  obtain ⟨η, hη, xe⟩ := near_root d0 pr hx
  let s : Finset ℕ := Finset.Ico 1 p
  have co : ∀ k ∈ s, ‖(k : Qp p) ^ (p - 1) - 1‖ < 1 := fun k hk => by
    obtain ⟨k1, kp⟩ := Finset.mem_Ico.1 hk
    have m := Int.ModEq.pow_card_sub_one_eq_one hp.out (n := (k : ℤ))
      (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun d => by
        have := Nat.le_of_dvd k1 d; omega).symm)
    obtain ⟨c, hc⟩ := m.symm.dvd
    have := congrArg (fun z : ℤ => (z : Qp p)) hc
    push_cast at this
    rw [this, mul_comm]
    exact norm_mul_lt_one_of_le_of_lt₂ (int_le c) PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃
  choose! F hF hF' using fun k hk => near_root d0 pr (co k hk)
  have inj : Set.InjOn F s := fun a ha b hb e => by
    obtain ⟨-, ap⟩ := Finset.mem_Ico.1 ha
    obtain ⟨-, bp⟩ := Finset.mem_Ico.1 hb
    by_contra ne
    have l : ‖(((a : ℤ) - b : ℤ) : Qp p)‖ < 1 := by
      push_cast
      refine norm_sub_lt_one_trans₄ (hF' a ha) ?_
      rw [e, norm_sub_rev]; exact hF' b hb
    have e1 : ‖(((a : ℤ) - b : ℤ) : Qp p)‖ = ‖(((a : ℤ) - b : ℤ) : ℚ_[p])‖ := by
      rw [← PadicAlgCl.norm_extends, map_intCast]
    rw [e1, Padic.norm_intCast_lt_one_iff] at l
    exact ne (by have := Int.eq_zero_of_abs_lt_dvd l (abs_lt.2 ⟨by omega, by omega⟩); omega)
  have im : s.image F = nthRootsFinset (p - 1) (1 : Qp p) := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun k hk => (mem_nthRootsFinset d0 1).2 (hF k hk))
    (by rw [Finset.card_image_of_injOn inj, Nat.card_Ico, pr.card_nthRootsFinset])
  obtain ⟨k, hk, ke⟩ := Finset.mem_image.1 (im ▸ (mem_nthRootsFinset d0 1).2 hη)
  exact ⟨k, norm_sub_lt_one_trans₄ xe (by rw [← ke, norm_sub_rev]; exact hF' k hk)⟩

theorem gal_norm (g : Γ p) (x : Qp p) : ‖g x‖ = ‖x‖ := ComplementsTheory.InducedEmbeddings.B.norm_gal g x

theorem galois_zeta_eq_or_eq_pow_prime (g : Γ p) : g (zt p) = zt p ∨ g (zt p) = zt p ^ p := by
  set z := zt p with hz
  have z1 : ‖z‖ ≤ 1 := norm_zeta_eq_one₂.le
  have zp : ‖z ^ p‖ ≤ 1 := (ball p).pow_mem z1 p
  have s1 : ‖z + z ^ p‖ ≤ 1 := (ball p).add_mem z1 zp
  obtain ⟨k, hk⟩ := near_int s1 (by
    have := norm_add_pow_sub_pow_add_pow_lt_one z1 zp
    rwa [← pow_mul, ← sq, zeta_pow_prime_sq, add_comm (z ^ p) z] at this)
  have t : (z * z ^ p) ^ (p - 1) = 1 := by
    rw [← pow_succ', ← pow_mul, ← n_eq, isPrimitiveRoot_zeta₂.pow_eq_one]
  have t1 : ‖z * z ^ p‖ ≤ 1 := (ball p).mul_mem z1 zp
  obtain ⟨l, hl⟩ := near_int t1 (by
    rw [show (z * z ^ p) ^ p = (z * z ^ p) ^ (p - 1) * (z * z ^ p) by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le], t, one_mul, sub_self, norm_zero]; exact one_pos)
  have fx : ∀ (a : Qp p) (m : ℕ), ‖a - m‖ < 1 → ‖g a - a‖ < 1 := fun a m h => by
    refine norm_sub_lt_one_trans₄ (b := (m : Qp p)) ?_ (by rwa [norm_sub_rev])
    rw [← map_natCast g m, ← map_sub, gal_norm]; exact h
  set y := g z with hy
  have y1 : ‖y‖ ≤ 1 := by rw [hy, gal_norm]; exact z1
  have yn : y ^ (p ^ 2 - 1) = 1 := by rw [hy, ← map_pow, isPrimitiveRoot_zeta₂.pow_eq_one, map_one]
  have e : (y - z) * (y - z ^ p) = y * (g (z + z ^ p) - (z + z ^ p)) - (g (z * z ^ p) - z * z ^ p) := by
    simp only [map_add, map_mul, ← hy]; ring
  have l2 : ‖(y - z) * (y - z ^ p)‖ < 1 := by rw [e]; exact norm_sub_lt_one_of_lt_one (norm_mul_lt_one_of_le_of_lt₂ y1 (fx _ k hk)) (fx _ l hl)
  by_cases c : ‖y - z‖ < 1
  · exact .inl (mu_sep yn isPrimitiveRoot_zeta₂.pow_eq_one c)
  · refine .inr (mu_sep yn (by rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zeta₂.pow_eq_one, one_pow]) ?_)
    rw [norm_mul] at l2
    by_contra c'
    exact not_le.2 l2 (one_le_mul_of_one_le_of_one_le (not_lt.1 c) (not_lt.1 c'))

theorem zeta_pow_prime_ne : zt p ^ p ≠ zt p := fun e => by
  have h : zt p ^ (p - 1) = 1 := by
    refine mul_right_cancel₀ zeta_ne_zero₃ ?_
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, e, one_mul]
  have d := isPrimitiveRoot_zeta₂.dvd_of_pow_eq_one _ h
  have := Nat.le_of_dvd (by have := hp.out.two_le; omega) d
  have : p * 2 ≤ p ^ 2 := (sq p).symm ▸ Nat.mul_le_mul_left p hp.out.two_le
  have := hp.out.two_le
  omega

theorem bot_iff {x : Qp p} : (∀ g : Γ p, g x = x) → ∃ a : ℚ_[p], algebraMap ℚ_[p] (Qp p) a = x := fun h =>
  IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed x).2 h)

theorem exists_zeta_quadratic_relation : ∃ s t : ℚ_[p], zt p ^ 2 = algebraMap _ _ s * zt p - algebraMap _ _ t := by
  set z := zt p with hz
  have sw : ∀ g : Γ p, g z = z ∧ g (z ^ p) = z ^ p ∨ g z = z ^ p ∧ g (z ^ p) = z := fun g => by
    rcases galois_zeta_eq_or_eq_pow_prime g with h | h
    · exact .inl ⟨h, by rw [map_pow, h]⟩
    · exact .inr ⟨h, by rw [map_pow, h, ← pow_mul, ← sq, zeta_pow_prime_sq]⟩
  obtain ⟨s, hs⟩ := bot_iff (x := z + z ^ p) fun g => by
    rcases sw g with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [map_add, a, b, add_comm]
  obtain ⟨t, ht⟩ := bot_iff (x := z * z ^ p) fun g => by
    rcases sw g with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [map_mul, a, b, mul_comm]
  exact ⟨s, t, by rw [hs, ht]; ring⟩

theorem K0_eq : K0 p = IntermediateField.adjoin ℚ_[p] {zt p} := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => ?_)
    (IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ isPrimitiveRoot_zeta₂.pow_eq_one))
  have : NeZero (p ^ 2 - 1) := ⟨n_pos.ne'⟩
  obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_zeta₂.eq_pow_of_pow_eq_one hx
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) i

theorem zeta_mem_cyclotomicField : zt p ∈ K0 p := by
  rw [K0_eq]; exact IntermediateField.mem_adjoin_simple_self _ _

theorem K0_fin : FiniteDimensional ℚ_[p] (K0 p) := by
  rw [K0_eq]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

theorem H0_open : IsOpen (H0 p : Set (Γ p)) :=
  have := K0_fin (p := p)
  IntermediateField.fixingSubgroup_isOpen _

theorem mem_K0 {x : Qp p} (h : ∀ g ∈ H0 p, g x = x) : x ∈ K0 p :=
  (InfiniteGalois.fixedField_fixingSubgroup (K0 p)).le fun g => h g g.2

theorem fix_K0 {g : Γ p} (hg : g ∈ H0 p) {x : Qp p} (hx : x ∈ K0 p) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem K0_repr {x : Qp p} (hx : x ∈ K0 p) : ∃ a b : ℚ_[p], x = algebraMap _ _ a + algebraMap _ _ b * zt p := by
  obtain ⟨s, t, q⟩ := exists_zeta_quadratic_relation (p := p)
  rw [K0_eq, ← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain rfl := hy; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    refine ⟨a * c - b * d * t, a * d + b * c + b * d * s, ?_⟩
    simp only [map_add, map_sub, map_mul]
    linear_combination (algebraMap ℚ_[p] (Qp p) b * algebraMap ℚ_[p] (Qp p) d) * q

theorem norm_padic_pow_sub_lt_one_fermat {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) : ‖(algebraMap _ (Qp p) c) ^ p - algebraMap _ _ c‖ < 1 := by
  rw [← map_pow, ← map_sub, PadicAlgCl.norm_extends]
  obtain ⟨z, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← PadicInt.coe_pow, ← PadicInt.coe_sub]
  refine PadicInt.mem_nonunits.1 (show z ^ p - z ∈ IsLocalRing.maximalIdeal ℤ_[p] from ?_)
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]

theorem norm_padic_pow_sq_sub_lt_one {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) : ‖(algebraMap _ (Qp p) c) ^ p ^ 2 - algebraMap _ _ c‖ < 1 := by
  set x := algebraMap ℚ_[p] (Qp p) c
  have n1 : ‖x‖ ≤ 1 := by rwa [PadicAlgCl.norm_extends]
  rw [sq, pow_mul]
  exact norm_sub_lt_one_trans₄ (norm_pow_sub_pow_lt_one₂ ((ball p).pow_mem n1 p) n1 (norm_padic_pow_sub_lt_one_fermat hc) p) (norm_padic_pow_sub_lt_one_fermat hc)

theorem coeff_le (a b : ℚ_[p]) :
    ‖a‖ ≤ ‖algebraMap _ (Qp p) a + algebraMap _ _ b * zt p‖ ∧
      ‖b‖ ≤ ‖algebraMap _ (Qp p) a + algebraMap _ _ b * zt p‖ := by
  set x := algebraMap _ (Qp p) a + algebraMap _ _ b * zt p with hx
  have nb : ‖algebraMap _ (Qp p) b * zt p‖ = ‖b‖ := by rw [norm_mul, norm_zeta_eq_one₂, mul_one, PadicAlgCl.norm_extends]
  have key : ‖b‖ ≤ ‖x‖ := by
    by_contra hlt
    push Not at hlt
    have b0 : algebraMap _ (Qp p) b ≠ 0 := by
      rw [Ne, map_eq_zero]; rintro rfl; simp at hlt; exact not_lt.2 (norm_nonneg _) hlt
    set c := -a / b
    have e : zt p - algebraMap _ _ c = x / algebraMap _ _ b := by
      simp only [c, map_div₀, map_neg, hx]; field_simp; ring
    have l : ‖zt p - algebraMap _ _ c‖ < 1 := by
      rw [e, norm_div, PadicAlgCl.norm_extends,
        div_lt_one (norm_pos_iff.2 fun h => b0 (by rw [h, map_zero]))]; exact hlt
    have c1 : ‖algebraMap _ (Qp p) c‖ = 1 := norm_one_of_near norm_zeta_eq_one₂ (by rwa [norm_sub_rev])
    have cq : ‖c‖ ≤ 1 := by rw [← PadicAlgCl.norm_extends, c1]
    exact zeta_pow_prime_ne (mu_sep (by rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zeta₂.pow_eq_one, one_pow]) isPrimitiveRoot_zeta₂.pow_eq_one
      (norm_sub_lt_one_trans₄ (norm_pow_sub_pow_lt_one₂ norm_zeta_eq_one₂.le c1.le l p) (norm_sub_lt_one_trans₄ (norm_padic_pow_sub_lt_one_fermat cq) (by rwa [norm_sub_rev]))))
  refine ⟨?_, key⟩
  have := IsUltrametricDist.norm_add_le_max x (-(algebraMap _ (Qp p) b * zt p))
  rw [norm_neg, nb, max_eq_left key, hx, add_neg_cancel_right, PadicAlgCl.norm_extends] at this
  exact this

theorem norm_pow_sq_sub_lt_one_of_mem_cyclotomicField {x : Qp p} (hx : x ∈ K0 p) (h1 : ‖x‖ ≤ 1) : ‖x ^ p ^ 2 - x‖ < 1 := by
  obtain ⟨a, b, rfl⟩ := K0_repr hx
  obtain ⟨la, lb⟩ := coeff_le a b
  have a1 := la.trans h1
  have b1 := lb.trans h1
  set A := algebraMap _ (Qp p) a with hA
  set B := algebraMap _ (Qp p) b * zt p with hB
  have An : ‖A‖ ≤ 1 := by rwa [hA, PadicAlgCl.norm_extends]
  have Bn : ‖B‖ ≤ 1 := by rwa [hB, norm_mul, norm_zeta_eq_one₂, mul_one, PadicAlgCl.norm_extends]
  have Ap := (ball p).pow_mem An p
  have Bp := (ball p).pow_mem Bn p
  have e1 : ‖(A + B) ^ p ^ 2 - (A ^ p ^ 2 + B ^ p ^ 2)‖ < 1 := by
    rw [sq, pow_mul, pow_mul A, pow_mul B]
    exact norm_sub_lt_one_trans₄ (norm_pow_sub_pow_lt_one₂ ((ball p).pow_mem ((ball p).add_mem An Bn) p) ((ball p).add_mem Ap Bp)
      (norm_add_pow_sub_pow_add_pow_lt_one An Bn) p) (norm_add_pow_sub_pow_add_pow_lt_one Ap Bp)
  refine norm_sub_lt_one_trans₄ e1 ?_
  rw [show A ^ p ^ 2 + B ^ p ^ 2 - (A + B) = (A ^ p ^ 2 - A) + (B ^ p ^ 2 - B) by ring]
  refine norm_add_lt_one_of_lt_one₃ (norm_padic_pow_sq_sub_lt_one a1) ?_
  rw [hB, mul_pow, zeta_pow_prime_sq, ← sub_mul, mul_comm]
  exact norm_mul_lt_one_of_le_of_lt₂ norm_zeta_eq_one₂.le (norm_padic_pow_sq_sub_lt_one b1)

theorem unram {x : Qp p} (hx : x ∈ K0 p) (h1 : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : Qp p)‖ := by
  obtain ⟨a, b, rfl⟩ := K0_repr hx
  obtain ⟨la, lb⟩ := coeff_le a b
  have f : ∀ c : ℚ_[p], ‖c‖ < 1 → ‖c‖ ≤ ‖(p : Qp p)‖ := fun c hc => by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)) p, PadicAlgCl.norm_extends, Padic.norm_p]
    have := PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (⟨c, hc.le⟩ : ℤ_[p]) (-1)
    simp only [zpow_neg_one, neg_add_cancel, zpow_zero] at this
    exact this.2 hc
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [PadicAlgCl.norm_extends]; exact f a (la.trans_lt h1)
  · rw [norm_mul, norm_zeta_eq_one₂, mul_one, PadicAlgCl.norm_extends]; exact f b (lb.trans_lt h1)

theorem zeta_pow_prime_pow_odd (m : ℕ) : zt p ^ p ^ (2 * m + 1) = zt p ^ p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, pow_add, pow_mul, zeta_pow_prime_sq, ih]

theorem isResidueDegree_unramifiedQuadratic_two : PeriodModule.RDx (H0 p) 2 := by
  refine ⟨⟨two_pos, fun x fx h1 => norm_pow_sq_sub_lt_one_of_mem_cyclotomicField (mem_K0 fx) h1⟩, fun f hf => ?_⟩
  by_contra hn
  obtain ⟨m, rfl⟩ : ∃ m, f = 2 * m + 1 := ⟨f / 2, by omega⟩
  have := hf.2 (zt p) (fun g hg => fix_K0 hg zeta_mem_cyclotomicField) norm_zeta_eq_one₂.le
  rw [zeta_pow_prime_pow_odd] at this
  exact zeta_pow_prime_ne (mu_sep (by rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zeta₂.pow_eq_one, one_pow]) isPrimitiveRoot_zeta₂.pow_eq_one this)

end ArtinAllFieldsProofs.LubinTateCrystallineCharacter
