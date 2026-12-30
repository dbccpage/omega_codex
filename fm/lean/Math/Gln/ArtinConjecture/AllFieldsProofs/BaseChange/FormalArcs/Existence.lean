import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.FormalArcExtension

open Polynomial

theorem formallySmooth_rat (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    Algebra.FormallySmooth ℚ K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  haveI := hs.isAlgebraic_field
  haveI : Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range ((↑) : s → K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

variable {A : Type} [CommRing A]

theorem exists_taylor {τ : A} (hτ : τ ∈ nonZeroDivisors A) {I : Ideal A} (hI : I = Ideal.span {τ})
    (s : ∀ k, A ⧸ I →+* A ⧸ I ^ k)
    (hs : ∀ {k l : ℕ} (h : k ≤ l),
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)).comp (s l) = s k)
    (hs1 : (Ideal.Quotient.factor (le_of_eq (pow_one I))).comp (s 1) = RingHom.id (A ⧸ I)) :
    ∃ F : A →+* PowerSeries (A ⧸ I),
      (∀ a, PowerSeries.constantCoeff (F a) = Ideal.Quotient.mk I a) ∧ F τ = PowerSeries.X := by
  have hτI : τ ∈ I := hI ▸ Ideal.mem_span_singleton_self τ
  let ψ : ∀ k, (A ⧸ I)[X] →+* A ⧸ I ^ k := fun k =>
    eval₂RingHom (s k) (Ideal.Quotient.mk _ τ)
  have hψC : ∀ k c, ψ k (C c) = s k c := fun k c => by simp [ψ]
  have hψX : ∀ k, ψ k X = Ideal.Quotient.mk _ τ := fun k => by simp [ψ]
  have hfac : ∀ {k l : ℕ} (h : k ≤ l) (q),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h) (ψ l q) = ψ k q := by
    intro k l h q
    have : (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)).comp (ψ l) = ψ k := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simpa [hψC] using RingHom.congr_fun (hs h) c
      · simp [hψX]
    exact RingHom.congr_fun this q
  have hres : ∀ (k : ℕ) (h : 1 ≤ k) (q),
      Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (Nat.one_le_iff_ne_zero.1 h)) (ψ k q)
        = q.coeff 0 := by
    intro k h q
    have h0 : Ideal.Quotient.factor (le_of_eq (pow_one I)) (ψ 1 q) = q.coeff 0 := by
      have : (Ideal.Quotient.factor (le_of_eq (pow_one I))).comp (ψ 1)
          = (Polynomial.constantCoeff : (A ⧸ I)[X] →+* A ⧸ I) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simpa [hψC] using RingHom.congr_fun hs1 c
        · simp [hψX, Ideal.Quotient.eq_zero_iff_mem, hτI]
      simpa using RingHom.congr_fun this q
    rw [← h0, ← hfac h q, Ideal.Quotient.factor_comp_apply]
  have hsurj : ∀ (k : ℕ) (a : A), ∃ q, ψ k q = Ideal.Quotient.mk _ a := by
    intro k a
    have H : ∀ i a, ∃ q a', Ideal.Quotient.mk (I ^ k) a
        = ψ k q + Ideal.Quotient.mk _ (τ ^ i * a') := by
      intro i
      induction i with
      | zero => exact fun a => ⟨0, a, by simp⟩
      | succ i ih =>
        intro a
        obtain ⟨q, a', e⟩ := ih a
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s k (Ideal.Quotient.mk I a'))
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact ⟨0, 0, Subsingleton.elim (h := Ideal.Quotient.subsingleton_iff.2 (pow_zero I ▸ Ideal.one_eq_top)) _ _⟩
        have : a' - b ∈ I := by
          have h1 := hres k hk (C (Ideal.Quotient.mk I a'))
          rw [hψC, ← hb, Ideal.Quotient.factor_mk, coeff_C_zero] at h1
          exact Ideal.Quotient.eq.1 h1.symm
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hI ▸ this)
        refine ⟨q + C (Ideal.Quotient.mk I a') * X ^ i, d, ?_⟩
        rw [e, map_add (ψ k), map_mul (ψ k), map_pow (ψ k), hψC, hψX, ← hb]
        simp only [← map_pow, ← map_mul, add_assoc, ← map_add]
        congr 2
        linear_combination -(τ ^ i) * hd
    obtain ⟨q, a', e⟩ := H k a
    refine ⟨q, ?_⟩
    rw [e, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hτI k)),
      add_zero]
  have hker : ∀ (k : ℕ) (q), ψ k q = 0 → ∀ d < k, q.coeff d = 0 := by
    intro k q hq d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      obtain ⟨r, rfl⟩ := Polynomial.X_pow_dvd_iff.2 fun j hj => ih j hj (hj.trans hd)
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ k r)
      rw [map_mul, map_pow, hψX, ← ha, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hI,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hq
      obtain ⟨b, hb⟩ := hq
      have : a ∈ I := by
        have hb' : (a - b * τ ^ (k - d)) * τ ^ d = 0 := by
          rw [sub_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hd.le]
          linear_combination -hb
        have hz := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hτ d)).1 hb'
        rw [sub_eq_zero] at hz
        rw [hz]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hτI _ (Nat.sub_pos_of_lt hd))
      rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← hres k (by omega) r, ← ha,
        Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact this
  choose P hP using hsurj
  let f : A → PowerSeries (A ⧸ I) := fun a => PowerSeries.mk fun j => (P (j + 1) a).coeff j
  have key : ∀ (a : A) (k : ℕ) (q), ψ k q = Ideal.Quotient.mk _ a → ∀ j < k,
      q.coeff j = PowerSeries.coeff j (f a) := by
    intro a k q hq j hj
    have h1 := hfac (Nat.succ_le_of_lt hj) q
    rw [hq, Ideal.Quotient.factor_mk] at h1
    have h2 := hker (j + 1) (q - P (j + 1) a) (by rw [map_sub, hP, sub_eq_zero, h1]) j j.lt_succ_self
    simpa [f, sub_eq_zero] using h2
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · ext j
    rw [← key 1 (j + 1) 1 (by simp) j j.lt_succ_self]
    simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  · intro a b
    ext j
    rw [← key (a * b) (j + 1) (P (j + 1) a * P (j + 1) b) (by simp [hP]) j j.lt_succ_self,
      Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [key a (j + 1) _ (hP _ _) p.1 (by omega), key b (j + 1) _ (hP _ _) p.2 (by omega)]
  · ext j
    rw [← key 0 (j + 1) 0 (by simp) j j.lt_succ_self]
    simp
  · intro a b
    ext j
    rw [← key (a + b) (j + 1) (P (j + 1) a + P (j + 1) b) (by simp [hP]) j j.lt_succ_self,
      Polynomial.coeff_add, map_add, key a (j + 1) _ (hP _ _) j j.lt_succ_self,
      key b (j + 1) _ (hP _ _) j j.lt_succ_self]
  · intro a
    show PowerSeries.constantCoeff (f a) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← key a 1 _ (hP 1 a) 0 one_pos,
      ← hres 1 le_rfl, hP, Ideal.Quotient.factor_mk]
  · refine PowerSeries.ext fun j => ?_
    show PowerSeries.coeff j (f τ) = _
    rw [← key τ (j + 1) X (hψX _) j j.lt_succ_self, Polynomial.coeff_X, PowerSeries.coeff_X]
    simp [eq_comm]

theorem exists_sections [Algebra ℚ A] (I : Ideal A) [I.IsMaximal] :
    ∃ s : ∀ k, A ⧸ I →+* A ⧸ I ^ k,
      (∀ {k l : ℕ} (h : k ≤ l),
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)).comp (s l) = s k) ∧
      (Ideal.Quotient.factor (le_of_eq (pow_one I))).comp (s 1) = RingHom.id (A ⧸ I) := by
  have : Algebra.FormallySmooth ℚ (A ⧸ I) := by
    let := Ideal.Quotient.field I
    have : CharZero (A ⧸ I) := charZero_of_injective_algebraMap
      (Ideal.instAlgebraQuotient ℚ I).algebraMap.injective
    exact @formallySmooth_rat (A ⧸ I) (Ideal.Quotient.field I) this (Ideal.instAlgebraQuotient ℚ I)
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq
    (AlgHom.id ℚ (A ⧸ I))
  refine ⟨fun k => (AdicCompletion.evalₐ I k).toRingHom.comp g.toRingHom, fun {k l} h => ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I l (g a)) = AdicCompletion.evalₐ I k (g a)
    induction g a using AdicCompletion.induction_on with
    | _ x =>
      rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
        Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      have := SModEq.sub_mem.1 (x.2 h).symm
      simpa using this
  · refine RingHom.ext fun a => ?_
    exact AlgHom.congr_fun hg a

theorem exists_arc {Ω O : Type} [Field Ω] [CharZero Ω] [CommRing O] {t : O}
    (ht : t ∈ nonZeroDivisors O) (φ : O →+* Ω) (hφ : ∀ a, φ a = 0 ↔ t ∣ a) (c : Ω) :
    ∃ arc : O →+* PowerSeries Ω,
      (∀ a, PowerSeries.constantCoeff (arc a) = φ a) ∧ arc t = PowerSeries.C c * PowerSeries.X := by
  let p : Ideal O := RingHom.ker φ
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  have hp : p = Ideal.span {t} := by
    ext a
    rw [RingHom.mem_ker, hφ, Ideal.mem_span_singleton]
  let A := Localization.AtPrime p
  have hu : ∀ y : p.primeCompl, IsUnit (φ y) := fun y => isUnit_iff_ne_zero.2 y.2
  let φ' : A →+* Ω := IsLocalization.lift hu
  let ι : O →+* A := algebraMap O A
  have hφι : ∀ a, φ' (ι a) = φ a := fun a => IsLocalization.lift_eq hu a
  have hint : ∀ y : nonZeroDivisors ℤ, IsUnit ((Int.castRingHom A) y) := by
    intro y
    have hy : ((y : ℤ) : O) ∈ p.primeCompl := fun hm => by
      have : φ ((y : ℤ) : O) = 0 := hm
      rw [map_intCast, Int.cast_eq_zero] at this
      exact nonZeroDivisors.coe_ne_zero y this
    have := IsLocalization.map_units A (⟨_, hy⟩ : p.primeCompl)
    rwa [map_intCast] at this
  letI : Algebra ℚ A := (IsLocalization.lift hint : ℚ →+* A).toAlgebra
  have hτ : ι t ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    have hx' : ι (a * t) = 0 := by
      have := congrArg (· * ι s) hx
      simp only [zero_mul] at this
      rw [mul_right_comm, IsLocalization.mk'_spec] at this
      rw [map_mul]; exact this
    obtain ⟨u, hu'⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl A _).1 hx'
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨u, (mul_right_mem_nonZeroDivisors_eq_zero_iff ht).1 ?_⟩
    rw [mul_assoc]; exact hu'
  let I : Ideal A := Ideal.span {ι t}
  have hI : I = IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact ((congrArg (Ideal.map ι) hp).trans
      (by rw [Ideal.map_span, Set.image_singleton])).symm
  haveI : I.IsMaximal := hI ▸ IsLocalRing.maximalIdeal.isMaximal A
  obtain ⟨s, hs, hs1⟩ := exists_sections I
  obtain ⟨F, hF0, hFt⟩ := exists_taylor hτ rfl s hs hs1
  have hIφ : ∀ a ∈ I, φ' a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hφι, (hφ t).2 dvd_rfl, mul_zero]
  refine ⟨(PowerSeries.rescale c).comp
    ((PowerSeries.map (Ideal.Quotient.lift I φ' hIφ)).comp (F.comp ι)), fun a => ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [PowerSeries.coeff_rescale, hF0]
    exact hφι a
  · simp [hFt, PowerSeries.rescale_X]

end ArtinAllFieldsProofs.FormalArcExtension
