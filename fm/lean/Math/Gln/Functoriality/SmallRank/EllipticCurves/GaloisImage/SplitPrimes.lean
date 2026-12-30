import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Mathlib
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationHasseWeil
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EllipticTateModule.Se

lemma frob_root {P : Ideal Zb} (hP : P.IsMaximal) {q : ℕ} (hq : q.Prime) (hqP : (q : Zb) ∈ P) {φ : G}
    (h : IsFrob ⊥ P φ) {m : ℕ} (hm : ¬ q ∣ m) {z : Qb} (hz : z ^ m = 1) (n : ℕ) : (φ ^ n) z = z ^ q ^ n := by
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero q)
  have hr : (m : Zb) ∉ P := fun c => hm (by exact_mod_cast (int_mem hq hP hqP m).1 (by exact_mod_cast c))
  have one : ∀ z : Qb, z ^ m = 1 → φ z = z ^ q := fun z hz => by
    let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero m0) (hz ▸ isIntegral_one)⟩
    have hy : y ^ m = 1 := NumberField.RingOfIntegers.ext hz
    have := kummer_eq (y := y ^ q) (y' := φ • y) hr (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← one_pow q, ← hy, ← pow_mul, mul_comm, pow_mul]
      exact P.pow_mem_of_mem a _ (Nat.pos_of_ne_zero m0)))
      (by rw [← smul_pow', ← pow_mul, mul_comm, pow_mul, hy, smul_one, one_pow])
      (by have := h.2 y; rwa [card_bot hq hP hqP] at this)
    exact congrArg (fun x : Zb => (x : Qb)) this
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, one z hz, ← pow_mul, pow_succ']

theorem exists_split_prime_not_pow_dvd_sub_one (hc : Chebotarev) (N : Fld) (B : Finset ℕ) (hN : FiniteDimensional ℚ N) : ∃ c : ℕ, ∀ b : ℕ,
    ∃ l : ℕ, l.Prime ∧ b < l ∧ SplC l N ∧ ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1 := by
  have := nf (⊥ : Fld)
  obtain ⟨N', f', hle, nN⟩ := exists_normal N
  obtain ⟨q, hq1, qp⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  have qB : ∀ p ∈ B, p < q := fun p hp => by have := Finset.le_sup (f := id) hp; simp at this; omega
  obtain ⟨P, hP, hqP⟩ := exists_over qp
  obtain ⟨σ, hσ⟩ := exists_frob ⊥ P
  have : (Gal N').Normal := ⟨fun x hx g => nN g x hx⟩
  have : Finite (G ⧸ Gal N') := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N')
  have : (Gal N').FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set n := (Gal N').index
  have n0 : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have gN : σ ^ n ∈ Gal N' := Subgroup.pow_index_mem _ σ
  refine ⟨q ^ n, fun b => ?_⟩
  set Mc := ∏ p ∈ B.filter Nat.Prime, p ^ q ^ n
  have M0 : 0 < Mc := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have := f'; have := fd_cyc M0
  obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := exists_normal (N' ⊔ cyc Mc)
  obtain ⟨P₂, hP₂, o, tu, φ, f1, f2⟩ := hc ⊥ Ω fΩ (IsGaloisOverRat₂.over nΩ bot_le) (σ ^ n) (Gal_bot _)
    ((Finset.range (b + 1) ∪ B).filter Nat.Prime) (by simp)
  obtain ⟨l, lp, lP⟩ := exists_prime_under P₂
  have lB : ∀ p ∈ B, p.Prime → p ≠ l := fun p hp pp e => o l (by simp [pp, ← e, hp]) lP
  have hN' : Gal Ω ≤ Gal N' := Gal_anti (le_sup_left.trans hΩ)
  have hφ : φ ∈ Gal N' := by simpa using mul_mem gN (inv_mem (hN' f2))
  refine ⟨l, lp, by_contra fun c => o l (by simp [lp]; omega) lP, fun P' hP' h' => (dec_all nN lp hP₂ lP
    (dec_le f' hP₂ (fun g hg => hN' (tu ⟨hg, Gal_bot g⟩)) f1 hφ) P' hP' h').trans (Gal_anti hle), fun p hp pp d => ?_⟩
  have : NeZero (p ^ q ^ n) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ q ^ n)
  have nd : ∀ r : ℕ, r.Prime → r ≠ p → ¬ r ∣ p ^ q ^ n := fun r rp ne c =>
    ne ((Nat.prime_dvd_prime_iff_eq rp pp).1 (rp.dvd_of_dvd_pow c))
  have e1 := frob_root hP₂ lp lP f1 (nd l lp (lB p hp pp).symm) hζ.pow_eq_one 1
  have e2 := frob_root hP qp hqP hσ (nd q qp (qB p hp).ne') hζ.pow_eq_one n
  have zM : ζ ∈ Ω := hΩ (le_sup_right (a := N') (IntermediateField.subset_adjoin _ _ (show ζ ^ Mc = 1 from
    hζ.pow_eq_one_iff_dvd _ |>.2 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, pp⟩)))))
  have e3 : (φ⁻¹ * σ ^ n) ζ = ζ := mem_Gal.1 f2 ζ zM
  have e5 : (σ ^ n) ζ = φ ζ := by
    have := congrArg φ e3; rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  have e4 : ζ ^ l = ζ := by
    rw [← Nat.sub_add_cancel lp.one_le, pow_succ, (hζ.pow_eq_one_iff_dvd _).2 d, one_mul]
  have e6 : ζ ^ q ^ n = ζ := by rw [← e2, e5, ← pow_one φ, e1, pow_one, e4]
  have h1 : ζ ^ (q ^ n - 1) = 1 := by
    have z0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ pp.ne_zero)
    apply mul_right_cancel₀ z0
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ qp.pos), e6, one_mul]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow n0 qp.one_lt)) ((hζ.pow_eq_one_iff_dvd _).1 h1)
  have := Nat.lt_pow_self pp.one_lt (n := q ^ n)
  omega
end EllipticTateModule.Se
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
namespace EllipticTateModule.Se

lemma isIntegral_of_mul_sub_one_eq_intCast {m : ℤ} {ω : Qb} (h : ω * (ω - 1) = m) : IsIntegral ℤ ω :=
  ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C m, by monicity!, by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast]
    linear_combination h⟩

theorem not_mem_Gal_adjoin_and_Ine_le_Gal_adjoin (N : Fld) (B : Finset ℕ) (b : ℕ) (s : ℤˣ) (hN : FiniteDimensional ℚ N) : ∃ (d : ℕ) (δ : Qb), d.Prime ∧ b < d ∧
    (s * d : ℤ) % 8 = 1 ∧ δ ^ 2 = ((s * d : ℤ) : Qb) ∧ (∀ p ∈ B, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
    (∃ g ∈ Gal N, g ∉ Gal (IntermediateField.adjoin ℚ {δ})) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := by
  have := nf (⊥ : Fld)
  obtain ⟨N', f', hle, nN⟩ := exists_normal N
  obtain ⟨n0, hn0⟩ := ram_bound f'
  set Q := ∏ p ∈ B.filter Nat.Prime, p
  have : NeZero (8 * Q) := ⟨Nat.mul_ne_zero (by norm_num) (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos).ne'⟩
  have ss : (s : ℤ) * s = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
  obtain ⟨d, hd, dp, hdm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8 * Q)
    (a := ((s : ℤ) : ZMod (8 * Q))) (s.isUnit.map (Int.castRingHom _)) (b + n0)
  obtain ⟨k, hk⟩ : ((8 * Q : ℕ) : ℤ) ∣ s * d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hdm, ← Int.cast_mul, ss, Int.cast_one, sub_self]
  have kR : ∀ (R : Type) [CommRing R], ((s : ℤ) : R) * (d : R) = 1 + 8 * (Q : R) * (k : R) ∧ ((s : ℤ) : R) * (s : R) = 1 :=
    fun R _ => ⟨by have := congrArg (Int.cast (R := R)) hk; push_cast at this; linear_combination this,
      by exact_mod_cast congrArg (Int.cast (R := R)) ss⟩
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (((s * d : ℤ)) : Qb) two_pos
  have hω : (1 + δ) / 2 * ((1 + δ) / 2 - 1) = ((2 * Q * k : ℤ) : Qb) := by
    push_cast at hδ ⊢; linear_combination hδ / 4 + (kR Qb).1 / 4
  let w : Zb := ⟨(1 + δ) / 2, isIntegral_of_mul_sub_one_eq_intCast hω⟩
  have hw : w * (w - 1) = 2 * (Q : Zb) * (k : Zb) := FaithfulSMul.algebraMap_injective Zb Qb (by
    rw [map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, map_natCast, map_intCast]; push_cast at hω; exact hω)
  have sg : ∀ g : G, g δ = δ ∨ g δ = -δ := fun g => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)
  have gw : ∀ g : G, g δ = -δ → g • w = 1 - w := fun g h => FaithfulSMul.algebraMap_injective Zb Qb (by
    rw [map_sub, map_one]; show g ((1 + δ) / 2) = 1 - (1 + δ) / 2; rw [map_div₀, map_add, map_one, h, map_ofNat]; ring)
  refine ⟨d, δ, dp, by omega, ?_, hδ, fun p hp pp P hP hpP g hg => mem_Gal_adjoin.2 ((sg g).resolve_right fun h => ?_), ?_,
    fun P hP hdP g hg => mem_Gal_adjoin.2 ((sg g).resolve_right fun h => hdP ?_)⟩
  · rw [show (s : ℤ) * d = 1 + 8 * (Q * k) by push_cast at hk; linear_combination hk]; simp [Int.add_mul_emod_self_left]
  · have hm : w * (w - 1) ∈ P := by
      rw [hw]; exact_mod_cast (int_mem pp hP hpP (2 * Q * k)).2 ((Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, pp⟩))) 2).mul_right k)
    have one : (1 : Zb) ∉ P := fun c => hP.ne_top ((Ideal.eq_top_iff_one _).2 c)
    have h1 := (smul_mem_iff_of_Dec hg w)
    have h2 := (smul_mem_iff_of_Dec hg (w - 1))
    rw [gw g h] at h1; rw [smul_sub, gw g h, smul_one] at h2
    rcases hP.isPrime.mem_or_mem hm with c | c
    · exact one (by simpa using P.add_mem (h1.2 c) c)
    · have c' : w ∈ P := by simpa using h2.2 c
      exact one (by have := P.sub_mem c' c; rwa [sub_sub_cancel] at this)
  · by_contra! c
    have δN : δ ∈ N' := hle (mem_of_fixed fun g hg => mem_Gal_adjoin.1 (c g hg))
    obtain ⟨P, hP, hdP⟩ := exists_over dp
    have D0 : (s : ℤ) * d ≠ 0 := mul_ne_zero s.ne_zero (by exact_mod_cast dp.ne_zero)
    let u : (⊥ : Fld)ˣ := Units.mk0 (((s * d : ℤ)) : (⊥ : Fld)) (by exact_mod_cast D0)
    have := dvd_ord (k := ⊥) (N := N') ⟨bot_le, fun g _ => nN g⟩ (P := P) (fun g hg => hn0 d dp (by omega) P hP hdP hg.1)
      (r := 2) u δN (by simp [u, hδ])
    have hv : (placeUnderMaximalIdeal₃ ⊥ P).asIdeal = Ideal.span {(((s * d : ℤ)) : 𝓞 (⊥ : Fld))} := by
      ext a; obtain ⟨n, rfl⟩ := bot_int a
      change _ ∈ P.under _ ↔ _
      rw [under_bot dp hP hdP, Ideal.mem_span_singleton]
      refine ⟨fun ⟨c, hc⟩ => ⟨(s * c : ℤ), by rw [hc]; push_cast; linear_combination (-((d : 𝓞 (⊥ : Fld)) * c)) * (kR (𝓞 (⊥ : Fld))).2⟩,
        fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨c, rfl⟩ := bot_int a
      have : n = (s : ℤ) * d * c := Int.cast_injective (α := 𝓞 (⊥ : Fld)) (by push_cast at ha ⊢; exact ha)
      exact ⟨s * c, by rw [this]; ring⟩
    have e : ord (placeUnderMaximalIdeal₃ ⊥ P) u = 1 := by
      rw [ord, show ((u : (⊥ : Fld))) = algebraMap (𝓞 (⊥ : Fld)) (⊥ : Fld) (((s * d : ℤ)) : 𝓞 (⊥ : Fld)) by simp [u],
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_singleton _ (by exact_mod_cast D0) hv]
      simp
    rw [e] at this; norm_num at this
  · have h1 : (1 - 2 * w) ^ 2 ∈ P := P.pow_mem_of_mem (by
      have := hg w; rwa [gw g h, show (1 : Zb) - w - w = 1 - 2 * w by ring] at this) 2 two_pos
    rw [show (1 - 2 * w) ^ 2 = ((s : ℤ) : Zb) * d by linear_combination 4 * hw - (kR Zb).1] at h1
    simpa [← mul_assoc, (kR Zb).2] using P.mul_mem_left ((s : ℤ) : Zb) h1
end EllipticTateModule.Se
end
section
namespace EllipticTateModule
theorem sel (hCh : CharactersWithLocalConditions.Chebotarev) : T.SplitPrimesBoundedPPart :=
  ⟨fun N B h => Se.exists_split_prime_not_pow_dvd_sub_one hCh N B h, fun N B b s h => Se.not_mem_Gal_adjoin_and_Ine_le_Gal_adjoin N B b s h⟩
theorem dck : T.HalfCartanSubgroups := Se.halfCartanSubgroups_holds
end EllipticTateModule
end
section
open NumberField Polynomial
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace RationalMapConversion
variable {F : Type} [Field F]

def conv (p : Polynomial (Polynomial F)) : MvPolynomial (Fin 2) F :=
  p.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem eval_conv (p : Polynomial (Polynomial F)) (x y : F) :
    MvPolynomial.eval ![x, y] (conv p) = p.evalEval x y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [conv, Polynomial.eval₂_add, hp, hq] at *
  | monomial n a =>
    have h : MvPolynomial.eval ![x, y] (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a) = a.eval x := by
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
      | monomial n c => simp [Polynomial.eval₂_monomial]
    simp [conv, Polynomial.evalEval, h]

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

omit [NumberField K] in
theorem rational (f : CMEllipticCurveModularity.Pt W →+ CMEllipticCurveModularity.Pt W) (h : CMEllipticCurveModularity.IsRational W f) : EllipticTateModule.IsRational W f := by
  obtain ⟨B, p, q, r, s, hB, h⟩ := h
  refine ⟨conv p, conv q, conv r, conv s, ?_⟩
  let g : AlgebraicClosure K × AlgebraicClosure K → Pts W := fun c =>
    if h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular c.1 c.2 then .some c.1 c.2 h else 0
  refine ((hB.image g).insert 0).subset ?_
  intro P hP
  cases P with
  | zero => exact Set.mem_insert _ _
  | some x y hxy =>
    refine Set.mem_insert_of_mem _ ⟨(x, y), ?_, by simp [g, hxy]⟩
    by_contra hb
    obtain ⟨h1, h2, h', h3⟩ := h x y hxy hb
    exact hP ⟨x, y, hxy, rfl, by simpa [eval_conv] using h1, by simpa [eval_conv] using h2,
      by simpa [eval_conv] using h', by simpa [eval_conv] using h3⟩

end RationalMapConversion

theorem main_of_cm_modular_hasseWeil : EllipticTateModule.CMEllipticCurveModularHasseWeil → CMEllipticCurveModularity.Main := by
  intro hM K _ _ W _ ⟨f, hf, hn⟩
  obtain ⟨⟨S, h1, h2, h3, h4⟩, hw⟩ := hM K W ⟨f, RationalMapConversion.rational W f hf, fun n => by
    by_contra hc
    exact hn n (AddMonoidHom.ext fun P => by
      by_contra hP
      exact hc ⟨P, by simpa using hP⟩)⟩
  refine ⟨⟨S, h1, h2, h3, fun v hv => ?_⟩, hw⟩
  obtain ⟨α, β, a, b, c⟩ := h4 v hv
  exact ⟨α, β, a, b, c⟩
end EllipticTateModule
end
end
