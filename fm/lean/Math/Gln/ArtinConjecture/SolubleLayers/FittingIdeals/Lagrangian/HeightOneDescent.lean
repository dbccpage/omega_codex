import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.Reduction

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) (y : PrimeSpectrum B)

noncomputable def sub : Subring (r.O ⊥) := (r.spec (bot_le : ⊥ ≤ y)).toRingHom.range

theorem mem_sub_of_approx {z : r.O ⊥} (h : ∀ n : ℕ, ∃ t : r.O y, r.uO ⊥ ^ n ∣ z - r.spec bot_le t) :
    z ∈ r.sub y := by
  choose t ht using h
  have key (n : ℕ) (a b : r.O y) : a ≡ b [SMOD (Ideal.span {r.uO y} ^ n • ⊤ : Ideal (r.O y))] ↔
      r.uO ⊥ ^ n ∣ r.spec bot_le a - r.spec bot_le b := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      ← map_sub, r.pow_dvd_spec_iff]
  obtain ⟨l, hl⟩ := IsPrecomplete.prec' (I := Ideal.span {r.uO y}) t fun {m n} hmn => (key _ _ _).2 (by
    simpa using ((pow_dvd_pow _ hmn).trans (ht n)).sub (ht m))
  refine ⟨l, (sub_eq_zero.1 (r.eq_zero_of_pow_dvd ⊥ fun n => ?_)).symm⟩
  simpa using (ht n).add ((key _ _ _).1 (hl n))

private lemma exists_frac (z : r.O ⊥) :
    ∃ a b : B, a ≠ 0 ∧ r.red ⊥ z * algebraMap B _ a = algebraMap B _ b := by
  obtain ⟨⟨b, a⟩, h⟩ := IsLocalization.surj (⊥ : PrimeSpectrum B).asIdeal.primeCompl (r.red ⊥ z)
  exact ⟨a, b, a.2, h⟩

private lemma inj : Function.Injective (algebraMap B (Localization.AtPrime y.asIdeal)) :=
  IsLocalization.injective _ y.asIdeal.primeCompl_le_nonZeroDivisors

private lemma approx_of_dvd {z : r.O ⊥} {a b : B} (ha : a ≠ 0)
    (h : r.red ⊥ z * algebraMap B _ a = algebraMap B _ b)
    (hd : algebraMap B (Localization.AtPrime y.asIdeal) a ∣ algebraMap B _ b) :
    ∃ t : r.O y, r.uO ⊥ ∣ z - r.spec bot_le t := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨t, rfl⟩ := r.red_surjective y t
  refine ⟨t, (r.red_eq_zero_iff _ _).1 ?_⟩
  rw [map_sub, sub_eq_zero, red_spec]
  refine mul_right_cancel₀ ((map_ne_zero_iff _ (inj ⊥)).2 ha) ?_
  rw [h, mul_comm]
  simpa using congrArg (specBar (bot_le : ⊥ ≤ y)) ht

variable [IsIntegrallyClosed B]

theorem mem_sub_of_height_one [IsNoetherianRing B] {z : r.O ⊥}
    (h : ∀ x ≤ y, x.asIdeal.height = 1 → z ∈ r.sub x) : z ∈ r.sub y := by
  refine r.mem_sub_of_approx y fun n => ?_
  induction n generalizing z with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hab⟩ := exists_frac r z
    have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
      isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
    obtain ⟨t, z', hz'⟩ := approx_of_dvd r y ha hab <|
      CA.dvd_of_height_one ((map_ne_zero_iff _ (inj y)).2 ha) fun P hP h1 _ => by
        let x : PrimeSpectrum B := ⟨P.comap (algebraMap B _), inferInstance⟩
        obtain ⟨v, rfl⟩ := h x (fun s hs => (IsLocalization.AtPrime.to_map_mem_maximal_iff
          (Localization.AtPrime y.asIdeal) y.asIdeal s).1 (IsLocalRing.le_maximalIdeal hP.ne_top hs))
          ((IsLocalization.height_under y.asIdeal.primeCompl P).trans h1)
        obtain ⟨⟨m, s⟩, hs⟩ := IsLocalization.surj x.asIdeal.primeCompl (r.red x v)
        refine ⟨algebraMap B _ s.1, s.2, ?_⟩
        rw [← map_mul]
        refine map_dvd _ ⟨m, inj ⊥ ?_⟩
        have := congrArg (specBar (bot_le : ⊥ ≤ x)) hs
        rw [map_mul, AlgHom.commutes, AlgHom.commutes, ← red_spec] at this
        rw [map_mul, map_mul, ← hab, ← this]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
    obtain ⟨t', c, hc⟩ := @ih z' fun x hx h1 => by
      obtain ⟨v, rfl⟩ := h x hx h1
      have e : r.spec bot_le (v - r.spec hx t) = r.uO ⊥ * z' := by simpa using hz'
      obtain ⟨v', hv'⟩ := (r.pow_dvd_spec_iff bot_le 1 _).1 ⟨z', by rw [pow_one]; exact e⟩
      refine ⟨v', mul_left_cancel₀ (r.localCompletion_uO_ne_zero ⊥) ?_⟩
      rw [← e, hv']; simp
    refine ⟨t + r.uO y * t', c, ?_⟩
    rw [map_add, map_mul, AlgHom.commutes]
    linear_combination hz' + r.uO ⊥ * hc

open Polynomial in
theorem mem_sub_of_sq (h2 : IsUnit (2 : r.O y)) {z : r.O ⊥} {d : r.O y} (hd : IsUnit d)
    (h : z ^ 2 = r.spec bot_le d) : z ∈ r.sub y := by
  obtain ⟨a, b, ha, hab⟩ := exists_frac r z
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  obtain ⟨t, ht⟩ := approx_of_dvd r y ha hab <| (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1
    ⟨r.red y d, specBar_injective bot_le (by
      simp only [map_mul, map_pow, AlgHom.commutes, ← red_spec, ← h, ← hab]; ring)⟩
  have h1 : r.uO y ∣ t ^ 2 - d := by
    rw [← pow_one (r.uO y), ← r.pow_dvd_spec_iff bot_le, map_sub, map_pow, ← h, pow_one]
    exact ht.trans ⟨-(z + r.spec bot_le t), by ring⟩
  have hu : IsUnit t := by
    by_contra hn
    have := Ideal.sub_mem _ (Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal _) (a := t) hn 2 two_pos)
      (Ideal.mem_of_dvd _ h1 (r.uO_mem_maximalIdeal y))
    exact this (by simpa)
  obtain ⟨s, hs, -⟩ := HenselianRing.is_henselian (I := Ideal.span {r.uO y}) (X ^ 2 - C d)
    (monic_X_pow_sub_C d two_ne_zero) t (by simpa [Ideal.mem_span_singleton] using h1)
    (IsUnit.map _ (by simpa [one_add_one_eq_two] using h2.mul hu))
  obtain rfl : s ^ 2 = d := by simpa [sub_eq_zero] using hs
  rw [map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  exacts [⟨s, rfl⟩, neg_mem ⟨s, rfl⟩]

end ArtinSoluble.Reduction
