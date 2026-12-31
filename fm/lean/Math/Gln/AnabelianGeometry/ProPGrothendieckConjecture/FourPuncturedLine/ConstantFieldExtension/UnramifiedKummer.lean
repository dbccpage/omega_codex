import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.InertiaFixesRoot
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PowerSeriesPrimeFactors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.UnramifiedClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open NumberField ProPGrothendieck.MeasureValuedCocycles Filter IsDedekindDomain

theorem valuation_eq_pow_of_inertia_fixes_root (F N : Type) [Field F] [NumberField F] [Field N] [Algebra F N] [IsAlgClosure F N] (v : HeightOneSpectrum (𝓞 F)) {l e : ℕ} (o : (l : 𝓞 F) ∈ v.asIdeal) {b : N} {x : F}
    (hb : b ^ e = algebraMap F N x) (h : ∀ w : Ideal (𝓞 N), w.IsMaximal → (l : 𝓞 N) ∈ w → ∀ g ∈ w.inertia (N ≃ₐ[F] N), g b = b) : ∃ t, v.valuation F x = t ^ e := by
  have := v.isMaximal
  obtain ⟨q, hq, f⟩ := gal_over F N v.asIdeal
  obtain ⟨L, _, _, hL⟩ := exists_finite_galois_intermediateField_mem F N b
  have : NumberField L := NumberField.of_module_finite F L
  have : IsAlgClosure L N := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  obtain ⟨w, hw⟩ := exists_heightOneSpectrum_eq_comap L N q hq
  obtain rfl : w.under (𝓞 F) = v := HeightOneSpectrum.ext (by rw [← f]; ext x; exact Iff.of_eq (congrArg (algebraMap _ (𝓞 L) x ∈ ·) hw))
  refine RestrictedRamification.B.exists_valuation_eq_pow_of_inertia_fixes_root F L w ⟨_, hL⟩ (fun g hg => ?_) (Subtype.ext hb)
  rw [hw, ← thIS F N L q hq] at hg
  obtain ⟨g, hg, rfl⟩ := hg
  exact Subtype.ext ((AlgEquiv.restrictNormal_commutes g L ⟨_, hL⟩).trans (h q hq (by simpa using f.ge o) g hg))

theorem dvd_padicValRat_of_inertia_fixes_root {N : Type} [Field N] [CharZero N] [IsAlgClosure ℚ N] {l e : ℕ} (hl : l.Prime) {b : N} {x : ℚ} (x0 : x ≠ 0)
    (hb : b ^ e = algebraMap ℚ N x) (h : ∀ w : Ideal (𝓞 N), w.IsMaximal → (l : 𝓞 N) ∈ w → ∀ g ∈ w.inertia (N ≃ₐ[ℚ] N), g b = b) : (e : ℤ) ∣ padicValRat l x := by
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨l, hl⟩
  obtain rfl : (Rat.HeightOneSpectrum.primesEquiv v).1 = l := congrArg Subtype.val hv
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime := ⟨hl⟩
  obtain ⟨t, ht⟩ := valuation_eq_pow_of_inertia_fixes_root ℚ N v (by
    have := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).1 dvd_rfl
    rwa [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), Ideal.apply_mem_of_equiv_iff] at this) hb h
  obtain ⟨d, rfl⟩ := v.valuation_surjective ℚ t
  rw [← map_pow] at ht
  have d0 : d ^ e ≠ 0 := fun z => x0 (by rwa [z, map_zero, Valuation.zero_iff] at ht)
  rw [(Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_iff] at ht
  change ite _ _ _ = ite _ _ _ at ht
  rw [if_neg x0, if_neg d0, WithZero.exp_inj, neg_inj, padicValRat.pow] at ht
  exact ⟨_, ht⟩

theorem exists_rat_padicValRat_eq (B : ℕ) : ∀ e : ℕ → ℤ, (∀ l ≥ B, l.Prime → e l = 0) → ∃ q : ℚ, q ≠ 0 ∧ ∀ l, l.Prime → padicValRat l q = e l := by
  induction B with
  | zero => exact fun e h => ⟨1, one_ne_zero, fun l hl => by simp [h l l.zero_le hl]⟩
  | succ B ih =>
    intro e h
    by_cases hB : B.Prime
    · obtain ⟨q, q0, hq⟩ := ih (Function.update e B 0) fun l a b => by
        by_cases c : l = B
        · simp [c]
        · rw [Function.update_of_ne c]; exact h l (by omega) b
      have b0 : (B : ℚ) ^ e B ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hB.ne_zero)
      refine ⟨q * B ^ e B, mul_ne_zero q0 b0, fun l hl => ?_⟩
      have := Fact.mk hl
      have := Fact.mk hB
      rw [padicValRat.mul q0 b0, hq l hl, padicValRat.zpow]
      by_cases c : l = B
      · subst c; simp
      · rw [Function.update_of_ne c, padicValRat.of_nat, padicValNat_primes c]; simp
    · exact ih e fun l a b => h l (by have : l ≠ B := fun z => hB (z ▸ b); omega) b

theorem rat_sq_eq_one_of_padicValRat_eq_zero {q : ℚ} (q0 : q ≠ 0) (h : ∀ l : ℕ, l.Prime → padicValRat l q = 0) : q ^ 2 = 1 := by
  have e : q.num.natAbs = q.den := (Nat.eq_iff_prime_padicValNat_eq _ _ (by simpa using q0) q.den_nz).2 fun l hl => by
    have := h l hl
    rw [padicValRat_def, padicValInt, sub_eq_zero] at this
    exact_mod_cast this
  have d : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [← q.num_div_den, div_pow, div_eq_one_iff_eq (pow_ne_zero _ d), ← e]
  simp

theorem exists_sq_eq_pow_of_dvd_padicValRat {q : ℚ} (q0 : q ≠ 0) {n : ℕ} (h : ∀ l : ℕ, l.Prime → (n : ℤ) ∣ padicValRat l q) : ∃ c : ℚ, q ^ 2 = c ^ n := by
  obtain ⟨c, c0, hc⟩ := exists_rat_padicValRat_eq (q.num.natAbs + q.den + 1) (fun l => padicValRat l q / n) fun l a _ => by
    rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by simpa using q0) (by omega)),
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt q.den_pos (by omega))]
    simp
  have := rat_sq_eq_one_of_padicValRat_eq_zero (div_ne_zero q0 (pow_ne_zero n c0)) fun l hl => by
    have := Fact.mk hl
    rw [padicValRat.div q0 (pow_ne_zero n c0), padicValRat.pow, hc l hl, Int.mul_ediv_cancel' (h l hl), sub_self]
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero n c0)), pow_right_comm] at this
  exact ⟨_, this⟩

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K] {ε : ℕ → K} {a : (K ≃ₐ[ℚ] K) → ℤ_[p]}

theorem exists_kummer_root_of_cocycle (ep : IsCompatiblePrimitiveRootSystem₅ p ε) (c : IsContinuousCyclotomicCocycle a) (n : ℕ) : ∃ (z : K) (q : ℚ), q ≠ 0 ∧ z ^ p ^ n = algebraMap ℚ K q ∧ ∀ g : K ≃ₐ[ℚ] K, g z = ε n ^ (a g).appr n * z := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have e1 := (ep n).1.pow_eq_one
  have k : ∀ i j : ℕ, (i : ZMod (p ^ n)) = j → ε n ^ i = ε n ^ j := fun i j e => by
    rw [pow_eq_pow_mod i e1, pow_eq_pow_mod j e1, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
  obtain ⟨z, z0, h⟩ := MarkedLine.hilbert90_isLocallyConstant_cocycle (fun g : K ≃ₐ[ℚ] K => ε n ^ (PadicInt.toZModPow n (a g)).val) (((isLocallyConstant_toZModPow₉ n).comp_continuous c.1).comp fun x => ε n ^ x.val)
    (fun _ => pow_ne_zero _ ((ep n).1.ne_zero (NeZero.ne _))) fun g h => by
      have : g (ε n) = ε n ^ (PadicInt.toZModPow n (cy p ℚ K g).1).val := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (K ≃ₐ[ℚ] K) K g) _ e1
      rw [map_pow, this, ← pow_mul, ← pow_add]
      refine k _ _ ?_
      rw [c.2, Nat.cast_add, Nat.cast_mul]
      simp only [ZMod.natCast_zmod_val, map_add, map_mul]
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (z ^ p ^ n)).2 fun g => by
    rw [map_pow, h, mul_pow, pow_right_comm, e1, one_pow, one_mul]
  refine ⟨z, q, fun q0 => pow_ne_zero _ z0 (by rw [← e, q0, map_zero]), e.symm, fun g => (h g).trans ?_⟩
  congr 1
  exact k _ _ (ZMod.natCast_zmod_val _)

omit hp in
theorem exists_algEquiv_restricting_local_aut {l : ℕ} [Fact l.Prime] (ι : K →+* PadicAlgCl l) (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) : ∃ g : K ≃ₐ[ℚ] K, ∀ z, ι (g z) = σ (ι z) := by
  let _ := ι.toAlgebra
  exact ⟨(σ.restrictScalars ℚ).restrictNormal K, fun z => AlgEquiv.restrictNormal_commutes _ K z⟩

theorem exists_eq_mul_prime_pow_of_kummer_character {l : ℕ} [Fact l.Prime] {x : ℚ_[l]} (h : IsLocalKummerCocycle ε a l x) {n : ℕ} {z : K} {q : ℚ} (q0 : q ≠ 0) (e : z ^ p ^ n = algebraMap ℚ K q)
    (f : ∀ g : K ≃ₐ[ℚ] K, g z = ε n ^ (a g).appr n * z) : ∃ c : ℚ_[l], x = q * c ^ p ^ n := by
  obtain ⟨-, ι, h⟩ := h
  obtain ⟨y, hy, h⟩ := h n
  have z0 : z ≠ 0 := fun z0 => q0 (by rwa [z0, zero_pow (NeZero.ne _), eq_comm, map_eq_zero] at e)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[l]) (y / ι z)).2 fun σ => by
    obtain ⟨g, hg⟩ := exists_algEquiv_restricting_local_aut ι σ
    have : ε n ^ (a g).appr n ≠ 0 := left_ne_zero_of_mul (f g ▸ (map_ne_zero g).2 z0)
    rw [map_div₀, h σ g hg, ← hg, f, map_mul, ← map_pow, mul_div_mul_left _ _ ((map_ne_zero ι).2 this)]
  refine ⟨c, (algebraMap _ (PadicAlgCl l)).injective ?_⟩
  rw [map_mul, map_pow, hc, div_pow, ← map_pow, e, hy, eq_ratCast, map_ratCast, map_ratCast, mul_div_cancel₀ _ (Rat.cast_ne_zero.2 q0)]

variable (p) in
theorem stated_property_of_auxiliary : CyclotomicCocycleAlgebraicPoint p := by
  intro K _ _ _ ε a x _ ep co ev lo kp
  choose z q q0 e f using exists_kummer_root_of_cocycle ep co
  have u : ∀ l : ℕ, l.Prime → IsUnramifiedCocycleAt a l → ∀ n, ((p ^ n : ℕ) : ℤ) ∣ padicValRat l (q n) - 0 := fun l hl h n => by
    rw [sub_zero]
    refine dvd_padicValRat_of_inertia_fixes_root hl (q0 n) (e n) fun w a b g m => ?_
    have : ((0 : ℤ_[p]).appr n : ZMod (p ^ n)) = 0 := map_zero (PadicInt.toZModPow n)
    obtain ⟨i, hi⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this
    rw [f, h w a b g m, hi, pow_mul, (ep n).1.pow_eq_one, one_pow, one_mul]
  obtain ⟨B, hB⟩ := eventually_atTop.1 ev
  have : ∀ l : ℕ, ∃ k : ℤ, l.Prime → (l ≥ B → k = 0) ∧ ∀ n, ((p ^ n : ℕ) : ℤ) ∣ padicValRat l (q n) - k := fun l => by
    by_cases h : l.Prime → IsUnramifiedCocycleAt a l
    · exact ⟨0, fun hl => ⟨fun _ => rfl, u l hl (h hl)⟩⟩
    obtain ⟨hl, h'⟩ := Classical.not_imp.1 h
    have := Fact.mk hl
    obtain ⟨y, hy⟩ : ∃ y, IsLocalKummerCocycle ε a l y := by
      by_cases c : l = p
      · subst c; exact ⟨x, kp⟩
      · exact (lo l c).resolve_right h'
    refine ⟨y.valuation, fun _ => ⟨fun b => (h (hB l b)).elim, fun n => ?_⟩⟩
    obtain ⟨c, hc⟩ := exists_eq_mul_prime_pow_of_kummer_character hy (q0 n) (e n) (f n)
    have y0 := hy.1
    rw [hc] at y0
    rw [hc, Padic.valuation_mul (left_ne_zero_of_mul y0) (right_ne_zero_of_mul y0), Padic.valuation_pow, Padic.valuation_ratCast]
    simp
  choose k hk using this
  obtain ⟨r, r0, hr⟩ := exists_rat_padicValRat_eq B k fun l a b => (hk l b).1 a
  have r1 : (r : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.2 r0
  have fin : IsOfFinOrder (algebraMap _ (PadicAlgCl p) ((x / r) ^ 2)) := HyperbolicCurves.isOfFinOrder_of_forall_fixed_root ⊤ ((map_ne_zero _).2 (pow_ne_zero _ (div_ne_zero kp.1 r1))) fun n => by
    obtain ⟨c, hc⟩ := exists_eq_mul_prime_pow_of_kummer_character kp (q0 n) (e n) (f n)
    obtain ⟨d, hd⟩ := exists_sq_eq_pow_of_dvd_padicValRat (div_ne_zero (q0 n) r0) (n := p ^ n) fun l hl => by
      have := Fact.mk hl
      rw [padicValRat.div (q0 n) r0, hr l hl]
      exact (hk l hl).2 n
    refine ⟨algebraMap _ _ (d * c ^ 2), fun τ _ => τ.commutes _, ?_⟩
    rw [← map_pow, mul_pow, ← Rat.cast_pow, ← hd, hc]
    congr 1
    push_cast; ring
  obtain ⟨m, m0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
  rw [← map_pow, map_eq_one_iff _ (algebraMap ℚ_[p] (PadicAlgCl p)).injective, ← pow_mul, div_pow, div_eq_one_iff_eq (pow_ne_zero _ r1)] at hm
  refine IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_
  rw [hm, ← Rat.cast_pow]
  exact isAlgebraic_ratCast ℚ _
end ProPGrothendieck.FourPuncturedLine.Z
