import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

open Polynomial

lemma inv_pow_le_padicComplex_norm_intCast (p : ℕ) [hp : Fact p.Prime] (s : ℕ) (d : ℤ) (hd : d ≠ 0) (hds : |d| ≤ 2 ^ s) :
    ((p : ℝ) ^ s)⁻¹ ≤ ‖(d : ℂ_[p])‖ := by
  have h1 : ‖(d : ℂ_[p])‖ = ‖(d : ℚ_[p])‖ := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  have h2 : ‖(d : ℚ_[p])‖ = ‖((d.natAbs : ℕ) : ℚ_[p])‖ := by
    rcases Int.natAbs_eq d with h | h
    · rw [show (d : ℚ_[p]) = ((d.natAbs : ℕ) : ℚ_[p]) by rw [← Int.cast_natCast, ← h]]
    · rw [show (d : ℚ_[p]) = -((d.natAbs : ℕ) : ℚ_[p]) by rw [← Int.cast_natCast, ← Int.cast_neg, ← h],
        norm_neg]
  obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hd) p hp.out.ne_one
  have hm1 : ‖(m : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  have h3 : ‖(d : ℚ_[p])‖ = ((p : ℝ) ^ e)⁻¹ := by
    rw [h2, hn]
    push_cast
    rw [norm_mul, norm_pow, Padic.norm_p, hm1, mul_one, inv_pow]
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hn
    exact hd hn
  have habs : d.natAbs ≤ 2 ^ s := by
    have : ((d.natAbs : ℕ) : ℤ) ≤ 2 ^ s := by rw [Int.natCast_natAbs]; exact hds
    exact_mod_cast this
  have hes : e ≤ s := by
    by_contra hc
    push_neg at hc
    have q1 : 2 ^ (s + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hc
    have q2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.out.two_le e
    have q3 : p ^ e ≤ p ^ e * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
    have q4 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have q5 : 0 < 2 ^ s := by positivity
    omega
  rw [h1, h3]
  exact inv_anti₀ (pow_pos (by exact_mod_cast hp.out.pos) _) (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hes)

lemma abs_coeff_le_two_pow_of_dvd (s : ℕ) (P f : ℤ[X]) (hP : P ≠ 0) (hdeg : P.natDegree ≤ s)
    (hc : ∀ k, |P.coeff k| ≤ 2 ^ s) (hf : f ∣ P) (k : ℕ) : |f.coeff k| ≤ 2 ^ (3 * s) := by
  obtain ⟨g, rfl⟩ := hf
  have hg : g ≠ 0 := right_ne_zero_of_mul hP
  have hfd : f.natDegree ≤ s := (natDegree_le_of_dvd (dvd_mul_right f g) hP).trans hdeg
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
    (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) (one_le_mahlerMeasure_of_ne_zero hg)
  rw [← Polynomial.map_mul, Polynomial.coeff_map,
    natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int] at h1
  have h2 := mahlerMeasure_le_sum_norm_coeff ((f * g).map (Int.castRingHom ℂ))
  have h3 : ((f * g).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤ ((s : ℝ) + 1) * 2 ^ s := by
    rw [Polynomial.sum_def]
    have hb : ∀ n ∈ ((f * g).map (Int.castRingHom ℂ)).support,
        ‖((f * g).map (Int.castRingHom ℂ)).coeff n‖ ≤ (2 : ℝ) ^ s := by
      intro n _
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
      have := hc n
      exact_mod_cast this
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    have hcard := card_supp_le_succ_natDegree ((f * g).map (Int.castRingHom ℂ))
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int] at hcard
    have hcard' : ((((f * g).map (Int.castRingHom ℂ)).support.card : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
      exact_mod_cast hcard.trans (by omega)
    exact mul_le_mul_of_nonneg_right hcard' (by positivity)
  have h4 : ((f.natDegree.choose k : ℕ) : ℝ) ≤ 2 ^ s := by
    have := (Nat.choose_le_two_pow f.natDegree k).trans (Nat.pow_le_pow_right (by norm_num) hfd)
    exact_mod_cast this
  have h5 : (s : ℝ) + 1 ≤ 2 ^ s := by
    have := s.lt_two_pow_self
    exact_mod_cast this
  have hM := mahlerMeasure_nonneg ((f * g).map (Int.castRingHom ℂ))
  have h6 : ‖((f.coeff k : ℤ) : ℂ)‖ ≤ (2 : ℝ) ^ (3 * s) := by
    rw [eq_intCast] at h1
    calc ‖((f.coeff k : ℤ) : ℂ)‖ ≤ ((f.natDegree.choose k : ℕ) : ℝ) * ((f * g).map (Int.castRingHom ℂ)).mahlerMeasure := h1
      _ ≤ 2 ^ s * (((s : ℝ) + 1) * 2 ^ s) := mul_le_mul h4 (h2.trans h3) hM (by positivity)
      _ ≤ 2 ^ s * (2 ^ s * 2 ^ s) := by gcongr
      _ = 2 ^ (3 * s) := by ring
  rw [Complex.norm_intCast] at h6
  exact_mod_cast h6

lemma pow_card_le_multiset_prod_real (a : ℝ) (ha : 0 ≤ a) (t : Multiset ℝ) (h : ∀ y ∈ t, a ≤ y) :
    a ^ Multiset.card t ≤ t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    have hb : a ≤ b := h b (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    exact mul_le_mul hb ht (pow_nonneg ha _) (ha.trans hb)

theorem smallFactor (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (s : ℕ) (hs : 2 ≤ s) (h : ¬Free x s (s ^ 4)) :
    ∃ Q : Polynomial ℤ, Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ s ∧ (∀ k, |Q.coeff k| ≤ 2 ^ (3 * s)) ∧
      ‖Polynomial.aeval x Q‖ < ((p : ℝ) ^ (s ^ 3 - 1))⁻¹ := by
  unfold Free at h
  push_neg at h
  obtain ⟨P, hP0, hPd, hPc, hPx⟩ := h
  by_contra hne
  push_neg at hne
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hPeq := P.eq_C_content_mul_primPart
  have hc0 : P.content ≠ 0 := fun h0 => hP0 (content_eq_zero_iff.mp h0)
  have hQ0 : P.primPart ≠ 0 := P.primPart_ne_zero
  have hprim := P.isPrimitive_primPart
  have hQP : P.primPart ∣ P := Dvd.intro_left _ hPeq.symm
  have hcb : |P.content| ≤ 2 ^ s := by
    have h1 := Int.natAbs_le_of_dvd_ne_zero (P.content_dvd_coeff P.natDegree)
      (leadingCoeff_ne_zero.mpr hP0)
    rw [Int.abs_eq_natAbs]
    calc ((P.content.natAbs : ℕ) : ℤ) ≤ ((P.coeff P.natDegree).natAbs : ℤ) := by exact_mod_cast h1
      _ = |P.coeff P.natDegree| := (Int.abs_eq_natAbs _).symm
      _ ≤ 2 ^ s := hPc _
  have hcn := inv_pow_le_padicComplex_norm_intCast p s P.content hc0 hcb
  have hnorm : ‖aeval x P‖ = ‖(P.content : ℂ_[p])‖ * ‖aeval x P.primPart‖ := by
    conv_lhs => rw [hPeq]
    rw [map_mul, norm_mul, aeval_C, eq_intCast]
  set fs := UniqueFactorizationMonoid.factors P.primPart with hfs
  have hass : Associated fs.prod P.primPart := UniqueFactorizationMonoid.factors_prod hQ0
  obtain ⟨u, hu⟩ := hass
  have hun : ‖aeval x (u : ℤ[X])‖ = 1 := by
    obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hru, aeval_C, eq_intCast]
    rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  have hprod : ‖aeval x P.primPart‖ = (fs.map (fun f => ‖aeval x f‖)).prod := by
    rw [← hu, map_mul, norm_mul, hun, mul_one, map_multiset_prod]
    have := map_multiset_prod (normHom : ℂ_[p] →*₀ ℝ) (fs.map (aeval x))
    rw [Multiset.map_map] at this
    simpa using this
  have hmem : ∀ f ∈ fs, ((p : ℝ) ^ (s ^ 3 - 1))⁻¹ ≤ ‖aeval x f‖ := by
    intro f hf
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor f hf
    have hfQ := UniqueFactorizationMonoid.dvd_of_mem_factors hf
    have hfP := hfQ.trans hQP
    refine hne f hirr ?_ ((natDegree_le_of_dvd hfP hP0).trans hPd) (abs_coeff_le_two_pow_of_dvd s P f hP0 hPd hPc hfP)
    by_contra h0
    push_neg at h0
    have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hu0 : IsUnit (f.coeff 0) := hprim _ (hf0 ▸ hfQ)
    exact hirr.not_isUnit (hf0 ▸ isUnit_C.mpr hu0)
  have hcard : Multiset.card fs ≤ s := by
    have hdeg : (fs.map natDegree).sum = fs.prod.natDegree := by
      rw [natDegree_multiset_prod]
      intro h0
      exact (UniqueFactorizationMonoid.irreducible_of_factor _ h0).ne_zero rfl
    have hle : Multiset.card fs ≤ (fs.map natDegree).sum := by
      have : Multiset.card (fs.map natDegree) • 1 ≤ (fs.map natDegree).sum := Multiset.card_nsmul_le_sum (by
        intro d hd
        obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hd
        have hirr := UniqueFactorizationMonoid.irreducible_of_factor f hf
        have hfQ := UniqueFactorizationMonoid.dvd_of_mem_factors hf
        by_contra h0
        push_neg at h0
        have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
        have hu0 : IsUnit (f.coeff 0) := hprim _ (hf0 ▸ hfQ)
        exact hirr.not_isUnit (hf0 ▸ isUnit_C.mpr hu0))
      simpa using this
    have hpd : fs.prod.natDegree ≤ s :=
      (natDegree_le_of_dvd (Dvd.intro _ hu) hQ0).trans ((natDegree_le_of_dvd hQP hP0).trans hPd)
    omega
  set a : ℝ := ((p : ℝ) ^ (s ^ 3 - 1))⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
  have hlow : a ^ s ≤ ‖aeval x P.primPart‖ := by
    rw [hprod]
    refine (pow_le_pow_of_le_one ha0 ha1 (by simpa using hcard)).trans ?_
    have := pow_card_le_multiset_prod_real a ha0 (fs.map (fun f => ‖aeval x f‖)) (by
      intro y hy
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hy
      exact hmem f hf)
    simpa using this
  have hexp : s + (s ^ 3 - 1) * s = s ^ 4 := by
    have h1 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ (by omega)
    zify [h1]
    ring
  have hfin : ((p : ℝ) ^ (s ^ 4))⁻¹ ≤ ‖aeval x P‖ := by
    rw [hnorm, ← hexp, pow_add, mul_inv, pow_mul, ← inv_pow ((p : ℝ) ^ (s ^ 3 - 1)) s]
    exact mul_le_mul hcn hlow (by positivity) (norm_nonneg _)
  linarith
