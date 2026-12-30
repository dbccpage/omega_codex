import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PowerSeriesPrimeFactors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PowerSeries LaurentSeries IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {O : ValuationSubring K} {ε : F →ₐ[K] K⸨X⸩}
theorem integralSeriesToLaurent_injective_of_valuationSubring : Function.Injective (io O) := by
  rw [io, RingHom.coe_comp]; exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)).comp (PowerSeries.map_injective O.subtype O.subtype_injective)
theorem aeval_mem_intermediateField₂ (E : IntermediateField K Ω) {x} (m : x ∈ E) (S : Polynomial K) : S.aeval x ∈ E := Polynomial.aeval_algHom_apply E.val ⟨x, m⟩ S ▸ (S.aeval (⟨x, m⟩ : E)).2
theorem integralSeriesToLaurent_ne_zero {a : O⟦X⟧} (h : a ≠ 0) : io O a ≠ 0 := (map_ne_zero_iff _ integralSeriesToLaurent_injective_of_valuationSubring).2 h
theorem integralSeriesToLaurent_C (c : O) : io O (C c) = algebraMap K _ c := by rw [io, RingHom.comp_apply, map_C]; rfl
theorem chart_aeval_map_eq_integralSeriesToLaurent {t : F} (h : ε t = io O X) (P : Polynomial O) : ε (Polynomial.aeval t (P.map O.subtype)) = io O P := by
  induction P using Polynomial.induction_on' with
  | add a b i j => simp [i, j]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial, h, integralSeriesToLaurent_C]
theorem exists_place_valuation_eq_one_of_not_dvd {q : O⟦X⟧} (j : Prime q) (n : ∀ e ≠ 0, ¬ q ∣ C e) {g : F} (hg : ε g = io O q) : ∃ U : ValuationSubring Ω, IsPlaceTrivialOnConstants K U ∧ U.valuation g < 1 ∧
    (∀ (f : F) a, ε f = io O a → f.1 ∈ U) ∧ ∀ (f : F) a, ε f = io O a → ¬ q ∣ a → U.valuation f = 1 := by
  let B : Subring F := {
    carrier := {f | ∃ a b, ¬ q ∣ b ∧ ε f * io O b = io O a}
    mul_mem' := fun ⟨a, b, x, y⟩ ⟨c, d, z, w⟩ => ⟨a * c, b * d, fun h => (j.dvd_or_dvd h).elim x z, by simp only [map_mul, ← y, ← w]; ring⟩
    add_mem' := fun ⟨a, b, x, y⟩ ⟨c, d, z, w⟩ => ⟨a * d + c * b, b * d, fun h => (j.dvd_or_dvd h).elim x z, by simp only [map_mul, map_add, ← y, ← w]; ring⟩
    one_mem' := ⟨1, 1, j.not_dvd_one, by simp⟩
    zero_mem' := ⟨0, 1, j.not_dvd_one, by simp⟩
    neg_mem' := fun ⟨a, b, x, y⟩ => ⟨-a, b, x, by simp [y]⟩ }
  have b1 : ∀ f a, ε f = io O a → f ∈ B := fun f a h => ⟨a, 1, j.not_dvd_one, by simpa using h⟩
  have b2 : ∀ f a, ε f = io O a → ¬ q ∣ a → f⁻¹ ∈ B := fun f a h x => ⟨1, a, x, by rw [map_inv₀, h, map_one, inv_mul_cancel₀ (integralSeriesToLaurent_ne_zero (by rintro rfl; simp at x))]⟩
  obtain ⟨U, u, v⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.map (algebraMap F Ω)) (Ideal.span {⟨g, g, b1 g q hg, rfl⟩}) fun h => by
    obtain ⟨⟨_, f, ⟨a, b, x, y⟩, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 h).exists_right_inv
    have e : g * f = 1 := Subtype.ext (Subtype.ext_iff.1 e :)
    exact x ⟨a, integralSeriesToLaurent_injective_of_valuationSubring (by rw [map_mul, ← y, ← hg, ← mul_assoc, ← map_mul, e, map_one, one_mul])⟩
  have u : ∀ f ∈ B, f.1 ∈ U := fun f m => u ⟨f, m, rfl⟩
  have l : U.valuation g < 1 := U.mem_nonunits_iff.1 (v ⟨_, Ideal.subset_span rfl, rfl⟩)
  have g0 : g.1 ≠ 0 := fun e => integralSeriesToLaurent_ne_zero j.ne_zero (by rw [← hg, show g = 0 from Subtype.ext e, map_zero])
  have k : ∀ c : O, ε (algebraMap K F c) = io O (C c) := fun c => by rw [integralSeriesToLaurent_C, ε.commutes]
  refine ⟨U, ⟨fun e => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim g0 (· (e ▸ ValuationSubring.mem_top _)), fun x a => mem_valuationSubring_of_isIntegral_base U (fun c => ?_) a.isIntegral⟩, l, fun f a h => u f (b1 f a h), fun f a h x =>
    ((U.valuation_le_one_iff _).2 (u f (b1 f a h))).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun e => ?_) (· (u _ (b2 f a h x)))⟩
  · by_cases m : c ∈ O
    · exact u _ (b1 _ _ (k ⟨c, m⟩))
    · simpa using u _ (b2 _ _ (k ⟨_, (O.mem_or_inv_mem c).resolve_left m⟩) (n _ fun e => m ((inv_eq_zero.1 (Subtype.ext_iff.1 e : c⁻¹ = 0)).symm ▸ O.zero_mem)))
  · rw [show f = 0 from Subtype.ext e, map_zero, eq_comm, map_eq_zero_iff _ integralSeriesToLaurent_injective_of_valuationSubring] at h
    simp [h] at x
theorem valuation_aeval_eq_valuation_sub {U : ValuationSubring Ω} (u : IsPlaceTrivialOnConstants K U) {t c : Ω} (m : t ∈ U) (a : IsAlgebraic K c) (l : U.valuation (t - c) < 1) (P : Polynomial K)
    (x : U.valuation (P.aeval t) < 1) (y : U.valuation (P.derivative.aeval t) = 1) : U.valuation (P.aeval t) = U.valuation (t - c) := by
  let _ : Algebra K U := ((algebraMap K Ω).codRestrict U fun c => u.2 _ (isAlgebraic_algebraMap c)).toAlgebra
  let i : U →ₐ[K] Ω := ⟨U.subtype, fun _ => rfl⟩
  obtain ⟨k, e⟩ := (P.map (algebraMap K U)).binomExpansion ⟨t, m⟩ (⟨c, u.2 c a⟩ - ⟨t, m⟩)
  have e := congrArg i e
  simp only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, map_sub, ← Polynomial.aeval_algHom_apply] at e
  replace e : P.aeval c = P.aeval t - (t - c) * (P.derivative.aeval t - k * (t - c)) := e.trans (by simp only [show ∀ z, i z = z.1 from fun _ => rfl]; ring)
  have w : U.valuation ((t - c) * (P.derivative.aeval t - k * (t - c))) = U.valuation (t - c) := by
    rw [map_mul, U.valuation.map_sub_eq_of_lt_left (y := k * (t - c)) (by rw [y, map_mul]; exact (mul_le_of_le_one_left' (U.valuation_le_one k)).trans_lt l), y, mul_one]
  have := U.valuation.map_sub_lt x (w.trans_lt l)
  have b : IsAlgebraic K (P.aeval c) := mem_algebraicClosure_iff.1 (aeval_mem_intermediateField₂ _ (mem_algebraicClosure_iff.2 a) P)
  rw [← e, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, or_iff_left (· (u.2 _ b.inv)), e, sub_eq_zero] at this
  rw [this, w]
variable [CharZero K] [IsAlgClosed Ω] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
omit [CharZero K] [IsAlgClosed Ω] in
theorem exists_denominator_of_isOpenDiscChart (ch : IsOpenDiscChart O ε) (f : F) : ∃ (g : F) (a b : _), g ≠ 0 ∧ ε g = io O b ∧ ε (f * g) = io O a := by
  obtain ⟨t, h⟩ := ch.1
  obtain ⟨a, b, b0, e⟩ := ch.2 f
  obtain ⟨P, w, w1, o⟩ := exists_polynomial_eq_mul_unit b
  have := chart_aeval_map_eq_integralSeriesToLaurent h P
  refine ⟨_, a * w, P, fun z => integralSeriesToLaurent_ne_zero (mul_ne_zero b0 w1.ne_zero) (by rw [← o, ← this, z, map_zero]), this, by rw [map_mul, this, o, map_mul, ← mul_assoc, e, map_mul]⟩
theorem powerSeriesPrimeFactor_key (ru : CompatibleRootsOfUnityExist₃) (ti : KummerCharactersInertiaOnLine) {D} (cv : Cv F D) (ch : IsOpenDiscChart O ε) (cd : DiscMissesPlaces O ε D) {p : ℕ} [Fact p.Prime] {ζ : ℕ → Ω} (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {P : Polynomial O} (j : Prime (P : O⟦X⟧))
    (n : ∀ e ≠ 0, ¬ (P : O⟦X⟧) ∣ C e) (dv : ¬ (P : O⟦X⟧) ∣ ↑P.derivative) (wd : ∀ (N : ℕ) (b : O⟦X⟧), ∃ (q : O⟦X⟧) (S : Polynomial O), b = P ^ N * q + S)
    {m k : ℕ} {r : Ω} {f : F} {a} (e : r ^ p ^ m = f) (o : ε f = io O (P ^ k * a)) (na : ¬ ↑P ∣ a)
    (fx : ∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, FinitelyGeneratedFields.In U s → s r = r) : p ^ m ∣ k := by
  have := cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have d := (hs_tr F).symm.trans cv.2.1
  obtain ⟨t, h⟩ := ch.1
  have co : ∀ S : Polynomial K, ((S.aeval t : F) : Ω) = S.aeval t.1 := fun S => (Polynomial.aeval_algHom_apply F.val t S).symm
  obtain ⟨U, u, l, b1, b2⟩ := exists_place_valuation_eq_one_of_not_dvd j n (chart_aeval_map_eq_integralSeriesToLaurent h P)
  obtain ⟨c, lc⟩ := exists_algebraicClosure_valuation_sub_lt_one d u (b1 t _ h)
  have ca := mem_algebraicClosure_iff.1 c.2
  have un := valuation_aeval_eq_valuation_sub u (b1 t _ h) ca lc (P.map O.subtype) (co _ ▸ l) (by rw [Polynomial.derivative_map, ← co]; exact b2 _ _ (chart_aeval_map_eq_integralSeriesToLaurent h _) dv)
  rw [← co] at un
  have hg := chart_aeval_map_eq_integralSeriesToLaurent h P
  have gs := co (P.map O.subtype)
  generalize Polynomial.aeval t (P.map O.subtype) = g at l un hg gs
  have p0 := integralSeriesToLaurent_ne_zero j.ne_zero
  have g0 : g.1 ≠ 0 := fun e => p0 (by rw [← hg, show g = 0 from Subtype.ext e, map_zero])
  have v0 : 0 < U.valuation g := by simpa [zero_lt_iff] using g0
  have tr : ∀ x ≠ 0, U.valuation x < 1 → Transcendental K x := fun x y z a => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 z).elim y (· (u.2 _ a.inv))
  have c0 : t.1 - c ≠ 0 := by simpa [un, zero_lt_iff] using v0
  have tt : Transcendental K t.1 := fun a => tr _ c0 lc (a.sub ca)
  have := isAlgebraic_over_simple_adjoin d tt
  obtain ⟨s, i, kz⟩ := ((ti p K Ω K⟮t.1⟯ (AdjoinSimple.gen K t.1) ζ rfl (fun o => tt (isAlgebraic_iff.1 o :)) ep).2.2 c ca).2 U u lc |>.2.1 1
  have sp : ∀ S : Polynomial K, s.1 (S.aeval t.1) = S.aeval t.1 := fun S => s.1.commutes ⟨_, aeval_mem_intermediateField₂ _ (mem_adjoin_simple_self K t.1) S⟩
  have sg : s.1 g = g := by rw [gs, sp]
  have s1 : ∀ (x : F) b, ε x = io O b → s.1 x = x := fun x b hx => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨e, e0, N, M, y⟩ := exists_valuation_pow_eq_pow_div_pow d (tr _ g0 l) (fun c => u.2 _ (isAlgebraic_algebraMap c)) l z
    obtain ⟨q, S, rfl⟩ := wd N b
    have := i _ (b1 ((x - Polynomial.aeval t (S.map O.subtype)) / g ^ N) q (by
      rw [map_div₀, map_sub, hx, chart_aeval_map_eq_integralSeriesToLaurent h, map_pow, hg, map_add, map_mul, map_pow, add_sub_cancel_right, mul_div_cancel_left₀ _ (pow_ne_zero _ p0)]))
    push_cast at this
    rw [co, map_div₀, map_sub s.1, map_pow, sg, sp, ← sub_div, sub_sub_sub_cancel_right, map_div₀, map_pow, div_lt_one₀ (pow_pos v0 _)] at this
    have w := (pow_le_of_le_one zero_le (this.le.trans (pow_le_one₀ zero_le l.le)) e0).trans_lt this
    rw [y, div_lt_iff₀ (pow_pos v0 _)] at w
    exact w.not_ge (mul_le_of_le_one_right' (pow_le_one₀ zero_le l.le)))
  have s2 : ∀ x : F, s.1 x = x := fun x => by
    obtain ⟨y, a, b, y0, c, d⟩ := exists_denominator_of_isOpenDiscChart ch x
    have := s1 _ _ d
    push_cast at this
    rwa [map_mul, s1 _ _ c, mul_left_inj' (by simpa using y0)] at this
  have sr : s.1 r = r := fx U u (fun x => let ⟨f, a, b, c⟩ := cd U u x; c (b1 f a b)) (.ofRingEquiv (f := s.1.toRingEquiv) s2) i
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (t.1 - c) (NeZero.pos (p ^ m))
  have z := kz m ρ hρ
  rw [((ru p Ω).2 ζ ep).1] at z
  have vf := b2 (f / g ^ k) a (by rw [map_div₀, o, map_pow, hg, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ p0)]) na
  push_cast at vf
  rw [map_div₀, map_pow, un, ← hρ, ← e, ← map_pow, ← pow_mul, mul_comm, pow_mul, ← map_div₀, ← div_pow, map_pow, pow_eq_one_iff_of_nonneg zero_le (NeZero.ne _), ← inv_eq_one, ← map_inv₀, inv_div] at vf
  exact (ep m).1.dvd_of_pow_eq_one k (eq_one_of_inertia_apply_eq_mul u i vf ((IsAlgebraic.of_pow (NeZero.pos (p ^ m)) ((ep m).1.pow_eq_one ▸ isAlgebraic_one)).pow k) (by rw [map_div₀, map_pow, z, sr, mul_pow, mul_div_assoc]))
end ProPGrothendieck.MarkedLine
