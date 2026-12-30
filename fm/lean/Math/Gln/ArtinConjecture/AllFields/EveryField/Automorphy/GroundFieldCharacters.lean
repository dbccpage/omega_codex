import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GroundFieldCharacters
open ArtinSoluble Cheb NumberField Function
variable {d : ℕ} {g : GQ} {v : QPlace}

theorem exists_sqrtNeg (d : ℕ) : ∃ r : Qb, r ^ 2 = -d ∧ 0 ≤ (Qb.toC r).im := by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (-d : Qb) two_pos
  obtain k | k := le_total (Qb.toC r).im 0
  exacts [⟨-r, by simpa, by simpa⟩, ⟨r, e, k⟩]

def rt (d : ℕ) : Qb := (exists_sqrtNeg d).choose
theorem sqrtNeg_sq₂ (d : ℕ) : rt d ^ 2 = -d := (exists_sqrtNeg d).choose_spec.1

theorem sqrtNeg_im_pos (h : 0 < d) : 0 < (Qb.toC (rt d)).im := lt_of_le_of_ne' (exists_sqrtNeg d).choose_spec.2 fun k => by
  have := congrArg (Qb.toC · |>.re) (sqrtNeg_sq₂ d)
  simp [sq, k] at this
  nlinarith [mul_self_nonneg (Qb.toC (rt d)).re, (Nat.cast_pos (α := ℝ)).2 h]

theorem map_sqrtNeg_eq_neg (h : g (rt d) ≠ rt d) : g (rt d) = -rt d := (sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, sqrtNeg_sq₂])).resolve_left h
theorem conj_sqrtNeg_ne (h : 0 < d) : Qb.conj (rt d) ≠ rt d := fun e => (sqrtNeg_im_pos h).ne' (Complex.conj_eq_iff_im.1 (by rw [← Qb.toComplex_conj, e]))

open Classical in
def ch (d : ℕ) : GQ →* ℤˣ := .mk' (fun g => if g (rt d) = rt d then 1 else -1) fun g h => by
  by_cases b : h (rt d) = rt d; simp [b]
  rw [if_neg b, AlgEquiv.mul_apply, map_sqrtNeg_eq_neg b, map_neg]
  by_cases a : g (rt d) = rt d; simp [a, ← map_sqrtNeg_eq_neg b, b]
  rw [if_neg a, map_sqrtNeg_eq_neg a]; simp

theorem quadraticChar_eq_one_iff : ch d g = 1 ↔ g (rt d) = rt d := by simp [ch]
theorem quadraticChar_conj (h : 0 < d) : ch d Qb.conj = -1 := if_neg (conj_sqrtNeg_ne h)
open Classical in
theorem continuous_quadraticChar (d : ℕ) : Continuous (ch d) := ((GQ.isLocallyConstant_apply (rt d)).comp fun x => if x = rt d then 1 else -1).continuous
theorem index_ker_ch_eq_two (h : 0 < d) : (ch d).ker.index = 2 :=
  Subgroup.index_eq_two_iff.2 ⟨Qb.conj, fun x => by rcases Int.units_eq_one_or (ch d x) with e | e <;> simp [e, quadraticChar_conj h]⟩

theorem exists_half {m : ℕ} (e : d + 1 = 4 * m) (h : ch d g ≠ 1) : ∃ t : AlgebraicIntegers₃, t * (1 - t) = m ∧ g • t = 1 - t := by
  have k : (1 + rt d) / 2 * (1 - (1 + rt d) / 2) = m := by
    have : (d + 1 : Qb) = 4 * m := mod_cast e
    linear_combination (this - sqrtNeg_sq₂ d) / 4
  refine ⟨⟨(1 + rt d) / 2, .X ^ 2 - .X + .C (m : ℤ), by monicity!, by simp; linear_combination -k⟩, Subtype.ext k, Subtype.ext ?_⟩
  change g ((1 + rt d) / 2) = 1 - (1 + rt d) / 2
  rw [map_div₀, map_add, map_one, map_ofNat, map_sqrtNeg_eq_neg (mt quadraticChar_eq_one_iff.2 h)]; ring

theorem quadraticChar_eq_one_of_split (h : 4 * v.char ∣ d + 1) (hg : g ∈ v.D) : ch d g = 1 := by_contra fun n => by
  obtain ⟨m, e⟩ := h
  obtain ⟨t, a, b⟩ := exists_half (e.trans (mul_assoc ..)) n
  have k := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := v.ideal) (x := t)
  rw [← QPlace.smul_ideal, QPlace.mem_D.1 hg, b] at k
  have := (v.isMaximal.isPrime.mem_or_mem (a ▸ (v.natCast_mem_iff _).2 ⟨m, rfl⟩)).elim id k.1
  exact v.ideal.one_notMem (by simpa using add_mem this (k.2 this))

theorem char_dvd_of_quadraticChar_ramified (h : 4 ∣ d + 1) (hg : g ∈ v.I) (n : ch d g ≠ 1) : v.char ∣ d := by
  obtain ⟨m, e⟩ := h
  obtain ⟨t, a, b⟩ := exists_half e n
  have : (d + 1 : AlgebraicIntegers₃) = 4 * m := mod_cast e
  rw [← v.natCast_mem_iff, show (d : AlgebraicIntegers₃) = (2 * t - 1) * (g • t - t) by rw [b]; linear_combination this - 4 * a]
  exact v.ideal.mul_mem_left _ (hg t)

theorem ch_eq_one_of_coprime {c : ℕ} (h : 4 ∣ d + 1) (k : 4 ∣ c + 1) (co : d.Coprime c) (hg : g ∈ v.I) (n : ch d g ≠ 1) : ch c g = 1 :=
  by_contra fun m => v.char_prime.ne_one (Nat.eq_one_of_dvd_coprimes co (char_dvd_of_quadraticChar_ramified h hg n) (char_dvd_of_quadraticChar_ramified k hg m))

theorem exists_inertia_ch_ne_one (h : 0 < d) : ∃ v : QPlace, ∃ g ∈ v.I, ch d g ≠ 1 := by
  by_contra! n
  exact conj_sqrtNeg_ne h (quadraticChar_eq_one_iff.1 ((minkowski (C := (ch d).ker) (isClosed_singleton.preimage (continuous_quadraticChar d)) n).ge trivial))

theorem exists_sgn {N : ℕ} (hN : N ≠ 0) : ∃ s : GQ →* (Fin 3 → ℤˣ), Continuous s ∧ Surjective s ∧ s Qb.conj = 1 ∧
    ∀ v : QPlace, v.char ∣ N → ∀ g ∈ v.D, s g = 1 := by
  have : NeZero N := ⟨hN⟩
  have l := (Nat.infinite_setOf_prime_and_eq_mod (q := 4 * N) isUnit_one.neg).natEmbedding
  have dv (i) : 4 * N ∣ (l i).1 + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp [(l i).2.2])
  refine ⟨.pi fun i => ch (l i) * ch (l 3), continuous_pi fun _ => (continuous_quadraticChar _).mul (continuous_quadraticChar _), fun a => MonoidHom.mem_range.1 ?_,
    funext fun i => by simp [quadraticChar_conj (l _).2.1.pos], fun v h g m => funext fun i => by simp [quadraticChar_eq_one_of_split ((mul_dvd_mul_left 4 h).trans (dv _)) m]⟩
  refine Subgroup.pi_mem_of_mulSingle_mem _ fun i => ?_
  obtain e | e := Int.units_eq_one_or (a i); rw [e, Pi.mulSingle_one]; exact one_mem _
  obtain ⟨v, g, m, n⟩ := exists_inertia_ch_ne_one (l i).2.1.pos
  have k (j) (ne : i.1 ≠ j) := ch_eq_one_of_coprime (dvd_of_mul_right_dvd (dv i)) (dvd_of_mul_right_dvd (dv j))
    ((Nat.coprime_primes (l _).2.1 (l _).2.1).2 (Subtype.val_injective.ne (l.injective.ne ne))) m n
  refine ⟨g, funext fun j => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  · simp [k 3 i.2.ne, e, (Int.units_eq_one_or _).resolve_left n]
  · simp [k 3 i.2.ne, k j (Fin.val_ne_of_ne ne), ne]

variable (p : ℕ) [hp : Fact p.Prime]

def om : GQ →* (ZMod p)ˣ := (Units.map PadicInt.toZMod.toMonoidHom).comp (padicCyclotomicCharacter₂ p).toMonoidHom

theorem modCyclotomicChar_val : (om p g).1 = PadicInt.toZMod (padicCyclotomicCharacter₂ p g).1 := rfl

theorem modCyclotomicChar_eq_one_iff₂ : om p g = 1 ↔ (p : ℤ_[p]) ∣ padicCyclotomicCharacter₂ p g - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one, Units.ext_iff]; rfl

theorem continuous_modCyclotomicChar : Continuous (om p) := by
  have : IsOpen {g | om p g = 1} := by
    simp only [modCyclotomicChar_eq_one_iff₂, ← PadicInt.norm_lt_one_iff_dvd]; exact isOpen_lt ((Units.continuous_val.comp (padicCyclotomicCharacter₂ p).continuous).sub continuous_const).norm continuous_const
  exact continuous_of_continuousAt_one _ (Filter.EventuallyEq.continuousAt (this.mem_nhds (map_one _)))

theorem exists_inertia_om_eq (h : v.char = p) (a) : ∃ g ∈ v.I, om p g = a := by
  have su := ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom _ su (.of_surjective _ su) a
  obtain ⟨g, m, rfl⟩ := padicCyclotomicCharacter_surjOn_inertia h u
  exact ⟨g, m, rfl⟩

theorem exists_prime (n N : ℕ) [NeZero n] : ∃ q e : ℕ, q.Prime ∧ N < q ∧ q - 1 = n * e ∧ ∀ l ≤ N, 0 < l → (l : ZMod q) ^ e = 1 := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have (l : ℕ) : ∃ y : AlgebraicIntegers₃, y ^ n = l := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) (NeZero.pos n)
    exact ⟨⟨y, .of_pow (NeZero.pos n) (hy ▸ (l : AlgebraicIntegers₃).2)⟩, RingOfIntegers.ext hy⟩
  choose y hy using this
  obtain ⟨w, hw, -, H⟩ := GQ.chebotarev (U := MulAction.stabilizer GQ z ⊓ ⨅ l : Fin (N + 1), MulAction.stabilizer GQ (y l))
    ((stabilizer_isOpen_of_isIntegral z).inter (by
      change IsOpen ((_ : Subgroup GQ) : Set GQ)
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun l => (GQ.isLocallyConstant_smul _).isOpen_fiber _)) 1 (N + n)
  obtain ⟨φ, hφ⟩ := w.exists_isFrob
  obtain ⟨e₁, e₂⟩ := Subgroup.mem_inf.1 (mul_one φ⁻¹ ▸ H φ hφ)
  replace e₁ := (hφ.inv_apply_root (Nat.coprime_of_lt_prime (NeZero.ne n) (by omega) w.char_prime).symm hz.pow_eq_one).symm.trans e₁
  obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' w.char_prime.one_le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 (cast_eq_of_pow hz ((pow_one z).trans e₁.symm)))
  refine ⟨_, e, w.char_prime, by omega, he, fun l le pos => ?_⟩
  have k := hφ (y l)
  rw [show φ⁻¹ • y l = y l from Subgroup.mem_iInf.1 e₂ ⟨l, by omega⟩, show w.char = n * e + 1 by omega, pow_succ, pow_mul, hy, sub_mem_comm_iff,
    ← sub_one_mul, ← Nat.cast_pow, ← Nat.cast_pred (by positivity)] at k
  obtain k | k := w.isMaximal.isPrime.mem_or_mem k
  · rwa [w.natCast_mem_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_pred (by positivity), sub_eq_zero, Nat.cast_pow] at k
  · have := Nat.le_of_dvd pos ((w.natCast_mem_iff l).1 (hy l ▸ w.ideal.pow_mem_of_mem k _ (NeZero.pos n))); omega

theorem exists_nu {N : ℕ} (hN : N ≠ 0) {V : Subgroup GQ} (hV : IsOpen (V : Set GQ)) : ∃ ν : GQ →* (ZMod p)ˣ, Continuous ν ∧
    (∀ v : QPlace, v.char ∣ N → ∀ g ∈ v.D, ν g = 1) ∧ ∀ a, ∃ g ∈ V, padicCyclotomicCharacter₂ p g = 1 ∧ ν g = a := by
  obtain ⟨B, hB⟩ := QPlace.exists_ram_bound hV
  have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
  obtain ⟨q, e, pr, lt, he, pw⟩ := exists_prime (p - 1) (N + B + p)
  have := Fact.mk pr
  obtain ⟨f, su, ker⟩ : ∃ f : (ZMod q)ˣ →* (ZMod p)ˣ, Surjective f ∧ ∀ u, u ^ e = 1 → f u = 1 := by
    have i : (powMonoidHom e : (ZMod q)ˣ →* _).range ≃* (ZMod p)ˣ := mulEquivOfCyclicCardEq (by
      have : e ≠ 0 := by rintro rfl; have := pr.two_le; omega
      rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units, ZMod.card_units, he]; simp [this])
    exact ⟨i.toMonoidHom.comp (MonoidHom.rangeRestrict _), i.surjective.comp (MonoidHom.rangeRestrict_surjective _), fun u h => i.map_eq_one_iff.2 (Subtype.ext h)⟩
  have c : Continuous (f.comp (om q)) := (continuous_of_discreteTopology (f := f)).comp (continuous_modCyclotomicChar q)
  refine ⟨_, c, fun v dv g m => ?_, su.forall.2 fun a => ?_⟩
  · have := Nat.le_of_dvd (by omega) dv
    have ne : v.char ≠ q := by omega
    obtain ⟨φ, hφ⟩ := v.exists_isFrob
    obtain ⟨j, i, hi, k⟩ := hφ.generates (U := (f.comp (om q)).ker) ((isOpen_discrete {1}).preimage c) m
    rwa [(QuotientGroup.eq_one_iff φ).2, (QuotientGroup.eq_one_iff i).2, one_pow, one_mul, QuotientGroup.eq_one_iff] at k
    · exact ker _ (Units.ext (by simp [modCyclotomicChar_val, padicCyclotomicCharacter_inertia ne hi]))
    · exact ker _ (Units.ext (by simpa [modCyclotomicChar_val, mul_pow, pw _ (by omega) v.char_prime.pos] using congrArg (PadicInt.toZMod · ^ e) (padicCyclotomicCharacter_frobenius ne hφ)))
  · obtain ⟨w, hw⟩ := QPlace.exists_char_eq pr
    obtain ⟨g, m, rfl⟩ := exists_inertia_om_eq q hw a
    exact ⟨g, hB w (by omega) m, padicCyclotomicCharacter_inertia (by omega) m, rfl⟩

variable {p} {N : ℕ} (odd : p ≠ 2) (hN : ¬ p ∣ N)
include odd hN

theorem exists_norm : ∃ d x y j : ℕ, N * p ∣ d + 1 ∧ x ^ 2 + d * y ^ 2 = p ^ (2 * j + 1) := by
  obtain ⟨y, e⟩ := hp.out.odd_of_ne_two odd
  have := hp.out.two_le
  have y0 : y ≠ 0 := by omega
  have N0 : N ≠ 0 := by rintro rfl; simp at hN
  have k := Nat.ModEq.pow_totient (((hp.out.coprime_iff_not_dvd.2 hN).mul_right ((Nat.coprime_of_lt_prime y0 (by omega) hp.out).pow_right 2)).pow_left 2)
  have j0 := (Nat.totient_pos (n := N * y ^ 2)).2 (by positivity)
  generalize (N * y ^ 2).totient = j at k j0
  rw [← pow_mul] at k
  have lt : 1 < p ^ (2 * j) := Nat.one_lt_pow (by omega) this
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' lt.le).1 k.symm
  have s0 : s ≠ 0 := by rintro rfl; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (n := N * p * s) (by positivity)
  refine ⟨d, y + 1, y, j, ⟨s, hd.symm⟩, ?_⟩
  zify [lt.le] at hs hd e ⊢
  linear_combination -(p : ℤ) * hs - y ^ 2 * hd - e

theorem exists_inert (B : ℕ) : ∃ q > B, q.Prime ∧ N ∣ q + 1 ∧ ¬ IsSquare (-(q : ZMod p)) := by
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let e := ZMod.chineseRemainder (hp.out.coprime_iff_not_dvd.2 hN).symm
  have u : IsUnit ((-1, -a) : ZMod N × ZMod p) := Prod.isUnit_iff.2 ⟨isUnit_one.neg, (Ne.isUnit (by rintro rfl; simp at ha)).neg⟩
  obtain ⟨q, q0, pr, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (u.map e.symm) B
  rw [e.eq_symm_apply, map_natCast, Prod.ext_iff] at h
  exact ⟨q, q0, pr, (ZMod.natCast_eq_zero_iff _ _).1 (by simp [show (q : ZMod N) = -1 from h.1]), by rwa [show (q : ZMod p) = -a from h.2, neg_neg]⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.GroundFieldCharacters
