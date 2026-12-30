import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.KummerOrderDivisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.GaloisFixedElements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PowerSeries LaurentSeries IntermediateField PadicInt
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {O : ValuationSubring K} {ε : F →ₐ[K] K⸨X⸩} [IsDiscreteValuationRing O]
theorem exists_powerSeries_eq_mul_pow (ch : IsOpenDiscChart O ε) {n : ℕ} (n0 : n ≠ 0) {g : F} {c d : O} {u v : O⟦X⟧} (c0 : c ≠ 0) (d0 : d ≠ 0) (u1 : constantCoeff u = 1) (v1 : constantCoeff v = 1)
    (h : io O (C c * u) * ε g ^ n = io O (C d * v)) : ∃ w, constantCoeff w = 1 ∧ v = u * w ^ n := by
  obtain ⟨a, b, b0, e⟩ := ch.2 g
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  have x : u * (C c * a) ^ (k + 1) = C (c ^ k * d) * v * b ^ (k + 1) := integralSeriesToLaurent_injective_of_valuationSubring (by
    simp only [map_mul, map_pow, ← e] at h ⊢
    linear_combination io O (C c) ^ k * io O b ^ (k + 1) * h)
  obtain ⟨y, o⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff n0).1 ((isUnit_iff_constantCoeff.2 (u1 ▸ isUnit_one)).dvd_mul_left.1 (Dvd.intro_left _ x.symm))
  rw [o, mul_comm b, mul_pow, ← mul_assoc, mul_left_inj' (pow_ne_zero _ b0)] at x
  have z := mul_ne_zero (pow_ne_zero k c0) d0
  obtain ⟨a, -, w, w1, rfl⟩ := exists_eq_C_mul_of_dvd_C z ((isUnit_iff_constantCoeff.2 (v1 ▸ isUnit_one)).dvd_mul_right.1 (((dvd_pow_self y n0).mul_left u).trans x.dvd))
  have : a ^ (k + 1) = c ^ k * d := by simpa [u1, v1, w1] using congrArg constantCoeff x
  rw [mul_pow, ← map_pow, this, mul_left_comm, mul_right_inj' (fun e => z (by simpa using congrArg constantCoeff e))] at x
  exact ⟨w, w1, x.symm⟩
variable [CharZero K] [IsAlgClosed Ω] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
theorem exists_kummer_root_const_mul_unit (ru : CompatibleRootsOfUnityExist₃) {D} (cv : Cv F D) (ch : IsOpenDiscChart O ε) (cd : DiscMissesPlaces O ε D) {p : ℕ} [Fact p.Prime] {ζ : ℕ → Ω} (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {m : ℕ} (κ : (Ω ≃ₐ[F] Ω) → Ω)
    (fx : ∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, FinitelyGeneratedFields.In U s → κ s = 1) (a : O⟦X⟧) : a ≠ 0 → ∀ (r : Ω) (f : F), r ^ p ^ m = f → (∀ s, s r = κ s * r) → ε f = io O a →
      ∃ (r : Ω) (f : F) (c : O) (v : O⟦X⟧), r ^ p ^ m = f ∧ (∀ s, s r = κ s * r) ∧ c ≠ 0 ∧ constantCoeff v = 1 ∧ ε f = io O (C c * v) := by
  induction a using (wellFounded_dvdNotUnit (α := O⟦X⟧)).induction with
  | _ a ih =>
  intro a0 r f e k o
  obtain ⟨c, c0, h⟩ | ⟨P, j, h, n, dv, wd⟩ := dvd_C_or_exists_polynomial_division a0
  · obtain ⟨c, c0, v, v1, rfl⟩ := exists_eq_C_mul_of_dvd_C c0 h
    exact ⟨r, f, c, v, e, k, c0, v1, o⟩
  obtain ⟨i, b, nb, rfl⟩ := WfDvdMonoid.max_power_factor' a0 j.not_isUnit
  obtain ⟨l, rfl⟩ := powerSeriesPrimeFactor_key ru (kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ ru) cv ch cd ep j n dv wd e o nb fun U u v s w => by rw [k, fx U u v s w, one_mul]
  obtain ⟨t, ht⟩ := ch.1
  have hg := chart_aeval_map_eq_integralSeriesToLaurent ht P
  generalize Polynomial.aeval t (P.map O.subtype) = g at hg
  have b0 := right_ne_zero_of_mul a0
  refine ih b ⟨b0, _, fun u => nb (u.dvd_mul_left.1 h), mul_comm ..⟩ b0 (r / g ^ l) (f / g ^ (p ^ m * l)) (by push_cast; rw [div_pow, e, ← pow_mul, mul_comm]) (fun s => ?_) ?_
  · rw [map_div₀, map_pow, k, show s g = g from s.commutes g, mul_div_assoc]
  · rw [map_div₀, o, map_pow, hg, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (integralSeriesToLaurent_ne_zero j.ne_zero))]
end
theorem markedLineKummerOrder_of : CompatibleRootsOfUnityExist₃ → PowerDivisibleElementsFinite → RationalPointDecomposition → LL := by
  intro ru ok _ p hp K Ω _ _ _ _ _ _ F D O cv hO ε ζ c ch cd ep cc ur
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := cv.2.2.2.1
  have := hs_gal F
  obtain ⟨_, _, -⟩ := (ok p K).2.2 O hO
  obtain ⟨-, r1, -, -, r2⟩ := (ru p Ω).2 ζ ep
  have fi : ∀ x : Ω, (∀ s : Ω ≃ₐ[F] Ω, s x = x) → ∃ f : F, x = f := exists_eq_coe_of_forall_galois_fixed F
  have z0 : ∀ m k, ζ m ^ k ≠ 0 := fun m k => pow_ne_zero _ ((ep m).1.ne_zero (NeZero.ne _))
  have : ∀ m, ∃ (r : Ω) (f : F) (d : O) (v : O⟦X⟧), r ^ p ^ m = f ∧ (∀ s : Ω ≃ₐ[F] Ω, s r = ζ m ^ (toZModPow m (c s)).val * r) ∧ d ≠ 0 ∧ constantCoeff v = 1 ∧ ε f = io O (C d * v) := fun m => by
    obtain ⟨r, r0, h⟩ := hilbert90_isLocallyConstant_cocycle (fun s : Ω ≃ₐ[F] Ω => ζ m ^ (toZModPow m (c s)).val) (((isLocallyConstant_toZModPow₆ p m).comp_continuous cc.1).comp fun x => ζ m ^ x.val) (fun _ => z0 _ _) fun s t => by
      simp only [cc.2]
      rw [(r1 ..).1, (r1 ..).2, map_pow, r2]
    obtain ⟨f, e⟩ := fi (r ^ p ^ m) fun s => by rw [map_pow, h, mul_pow, ← pow_mul, mul_comm _ (p ^ m), pow_mul, (ep m).1.pow_eq_one, one_pow, one_mul]
    obtain ⟨g, a, b, g0, x, y⟩ := exists_denominator_of_isOpenDiscChart ch f
    obtain ⟨k, w⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p ^ m))
    have o : ε (f * g ^ p ^ m) = io O (a * b ^ k) := by rw [w, pow_succ', ← mul_assoc, map_mul, y, map_pow, x, map_mul, map_pow]
    refine exists_kummer_root_const_mul_unit ru cv ch cd ep _ (fun U u v s w => by simp [ur U u v s w]) _ (fun z => ?_) (r * g) _ (by push_cast; rw [mul_pow, e]) (fun s => by rw [map_mul, h, show s g = g from s.commutes g, mul_assoc]) o
    rw [z, map_zero, _root_.map_eq_zero] at o
    exact mul_ne_zero (by rintro rfl; exact pow_ne_zero _ r0 e) (pow_ne_zero _ g0) o
  choose r f d u e k d0 u1 o using this
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have : CompactSpace O := isCompact_iff_compactSpace.1 (by convert isCompact_closedBall (0 : K) 1; ext; simp [hO] : IsCompact (O : Set K))
  have : IsTopologicalRing O := inferInstanceAs (IsTopologicalRing O.toSubring)
  obtain ⟨U, U1, h⟩ := exists_limit_unit_mul_prime_pow_powers p u u1 fun m => by
    have r0 : r m ≠ 0 := fun z => by
      have := o m
      rw [show f m = 0 from Subtype.ext (by rw [← e, z, zero_pow (NeZero.ne _)]; rfl), map_zero, eq_comm, map_eq_zero_iff _ integralSeriesToLaurent_injective_of_valuationSubring] at this
      simpa [u1, d0] using congrArg constantCoeff this
    obtain ⟨g, x⟩ := fi (r (m + 1) ^ p / r m) fun s => by
      rw [map_div₀, map_pow, k, k, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, (ep m).2, ← cast_toZModPow m (m + 1) m.le_succ, ZMod.cast_eq_val, ZMod.val_natCast,
        ← pow_eq_pow_mod _ (ep m).1.pow_eq_one, mul_div_mul_left _ _ (z0 _ _)]
    refine exists_powerSeries_eq_mul_pow ch (g := g) (NeZero.ne _) (d0 m) (d0 (m + 1)) (u1 _) (u1 _) ?_
    rw [← o, ← o, ← map_pow, ← map_mul]
    refine congrArg ε (Subtype.ext ?_)
    push_cast
    rw [← e, ← e, ← x, ← mul_pow, mul_div_cancel₀ _ r0, ← pow_mul, pow_succ']
  refine ⟨r, U, ⟨U1, fun m => ?_⟩, fun s m => k m s⟩
  obtain ⟨v, v1, x⟩ := h m
  exact ⟨f m, d m, v, e m, by simpa using d0 m, v1, by rw [o, map_mul, integralSeriesToLaurent_C, x]⟩
end ProPGrothendieck.MarkedLine
