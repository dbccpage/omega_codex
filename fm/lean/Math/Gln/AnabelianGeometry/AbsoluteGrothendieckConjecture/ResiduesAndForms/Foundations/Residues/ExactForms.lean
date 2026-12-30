import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalDerivative

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

variable {k : Type*} [Field k] [CharZero k]

theorem exact_natDegree_le_pred {R P : k[X]} (hR : R.degree < P.degree) :
    R.natDegree ≤ P.natDegree - 1 := by
  by_cases hR0 : R = 0
  · simp [hR0]
  · have := natDegree_lt_natDegree hR0 hR
    omega

theorem exact_degree_mul_lt {R P Q : k[X]} (hR : R.degree < P.degree) (hQ : Q ≠ 0) :
    (R * Q).degree < (P * Q).degree := by
  have hP : P ≠ 0 := by rintro rfl; simp at hR
  by_cases hR0 : R = 0
  · rw [hR0, zero_mul, degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
    exact mul_ne_zero hP hQ
  · apply degree_lt_degree
    rw [natDegree_mul hR0 hQ, natDegree_mul hP hQ]
    have := natDegree_lt_natDegree hR0 hR
    omega

theorem exact_split {p B : k[X]} (hp : p.Monic) (hirr : Irreducible p) (hB : B ≠ 0) :
    B = p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p *
        (B /ₘ p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p) ∧
      ¬ p ∣ B /ₘ p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p := by
  have h := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr hB
  rw [hp.normalize_eq_self] at h
  have h1 : p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p ∣ B :=
    pow_dvd_of_le_emultiplicity (by rw [h])
  have h2 : ¬ p ^ ((UniqueFactorizationMonoid.normalizedFactors B).count p + 1) ∣ B :=
    not_pow_dvd_of_emultiplicity_lt (by rw [h]; exact_mod_cast Nat.lt_succ_self _)
  have hm : (p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p).Monic := hp.pow _
  have hsplit := modByMonic_add_div B (p ^ (UniqueFactorizationMonoid.normalizedFactors B).count p)
  rw [(modByMonic_eq_zero_iff_dvd hm).2 h1, zero_add] at hsplit
  refine ⟨hsplit.symm, fun hd => h2 ?_⟩
  conv_rhs => rw [← hsplit]
  rw [pow_succ]
  exact mul_dvd_mul_left _ hd

theorem exact_principalNum_spec {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : IsPrincipalNum p g (principalNum p g) := by
  have hex : ∃ R : k[X], IsPrincipalNum p g R := by
    have hC : ¬ p ∣ poleCofactor p g := (exact_split hp hirr g.denom_ne_zero).2
    have hcop : IsCoprime (p ^ poleOrd p g) (poleCofactor p g) :=
      ((hirr.coprime_iff_not_dvd).2 hC).pow_left
    obtain ⟨u, v, huv⟩ := hcop
    have hm : (p ^ poleOrd p g).Monic := hp.pow _
    refine ⟨(g.num * v) %ₘ p ^ poleOrd p g, degree_modByMonic_lt _ hm, ?_⟩
    have h := modByMonic_add_div (g.num * v) (p ^ poleOrd p g)
    exact ⟨g.num * u + (g.num * v /ₘ p ^ poleOrd p g) * poleCofactor p g, by
      linear_combination (-poleCofactor p g) * h + (-g.num) * huv⟩
  unfold principalNum
  rw [dif_pos hex]
  exact hex.choose_spec

theorem exact_res_eq {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (U W : k[X]) (n : ℕ)
    (hW0 : W ≠ 0) (hW : ¬ p ∣ W) (R : k[X]) (hR : R.degree < (p ^ n).degree)
    (hd : p ^ n ∣ U - R * W) (h : RatFunc k)
    (hh : algebraMap k[X] (RatFunc k) U / algebraMap k[X] (RatFunc k) (p ^ n * W) = h) :
    res p h = R.coeff ((p ^ n).natDegree - 1) := by
  have hprime : Prime p := hirr.prime
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpn0 : p ^ n * W ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hW0
  have cross : h.num * (p ^ n * W) = U * h.denom := by
    have e1 := (RatFunc.num_div_denom h).trans hh.symm
    rw [div_eq_div_iff (by simpa using h.denom_ne_zero) (by simpa using hpn0), ← map_mul,
      ← map_mul] at e1
    exact IsFractionRing.injective k[X] (RatFunc k) e1
  have hB : h.denom = p ^ poleOrd p h * poleCofactor p h := (exact_split hp hirr h.denom_ne_zero).1
  have hC : ¬ p ∣ poleCofactor p h := (exact_split hp hirr h.denom_ne_zero).2
  obtain ⟨hR0, S, hS⟩ := exact_principalNum_spec hp hirr h
  obtain ⟨T, hT⟩ := hd
  have hmn : poleOrd p h ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : p ^ (n + 1) ∣ h.num * (p ^ n * W) := by
      rw [cross, hB]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow p hlt) _) _
    have h2 : p ∣ h.num * W := by
      rw [pow_succ, show h.num * (p ^ n * W) = p ^ n * (h.num * W) by ring] at h1
      exact (mul_dvd_mul_iff_left (pow_ne_zero n hp0)).1 h1
    rcases hprime.dvd_or_dvd h2 with h3 | h3
    · have h4 : p ∣ h.denom := by
        rw [hB]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact hirr.not_isUnit ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' h3 h4)
    · exact hW h3
  have hn : p ^ n = p ^ poleOrd p h * p ^ (n - poleOrd p h) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hkey : p ^ poleOrd p h * ((principalNum p h * p ^ (n - poleOrd p h) - R) *
      (poleCofactor p h * W) - p ^ n * (T * poleCofactor p h - S * W)) = 0 := by
    linear_combination cross - (principalNum p h * poleCofactor p h * W) * hn -
      (p ^ n * W) * hS + (R * W + p ^ n * T) * hB + h.denom * hT
  have hkey2 : p ^ n ∣ (principalNum p h * p ^ (n - poleOrd p h) - R) * (poleCofactor p h * W) := by
    have := mul_left_cancel₀ (pow_ne_zero (poleOrd p h) hp0) (hkey.trans (mul_zero _).symm)
    exact ⟨T * poleCofactor p h - S * W, sub_eq_zero.1 this⟩
  have hcop : IsCoprime (p ^ n) (poleCofactor p h * W) := by
    refine IsCoprime.pow_left ((hirr.coprime_iff_not_dvd).2 fun hd => ?_)
    rcases hprime.dvd_or_dvd hd with h3 | h3
    exacts [hC h3, hW h3]
  have hdiff : principalNum p h * p ^ (n - poleOrd p h) - R = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hkey2) ?_
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ hR)
    rw [hn]
    exact exact_degree_mul_lt hR0 (pow_ne_zero _ hp0)
  have hRe : R = principalNum p h * p ^ (n - poleOrd p h) := (sub_eq_zero.1 hdiff).symm
  unfold res
  rw [hRe]
  by_cases hm0 : poleOrd p h = 0
  · have : principalNum p h = 0 := by
      rw [hm0, pow_zero] at hR0
      exact eq_zero_of_dvd_of_degree_lt (one_dvd _) hR0
    simp [this]
  · have hd1 : 1 ≤ p.natDegree := Irreducible.natDegree_pos hirr
    have hm1 : 1 ≤ (p ^ poleOrd p h).natDegree := by
      rw [natDegree_pow]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm0 (by omega))
    have hle := exact_natDegree_le_pred hR0
    have hidx : (p ^ n).natDegree - 1 =
        ((p ^ poleOrd p h).natDegree - 1) + (p ^ (n - poleOrd p h)).natDegree := by
      rw [hn, (hp.pow _).natDegree_mul (hp.pow _)]
      omega
    rw [hidx, coeff_mul_add_eq_of_natDegree_le hle le_rfl, (hp.pow _).coeff_natDegree, mul_one]

theorem coeff_wronskian_eq_zero_of_degree_lt {R P : k[X]} (hR : R.degree < P.degree) :
    (derivative R * P - R * derivative P).degree < (P ^ 2).degree ∧
      (derivative R * P - R * derivative P).coeff (2 * P.natDegree - 1) = 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hR
  by_cases hN : P.natDegree = 0
  · have hR0 : R = 0 := by
      by_contra hne
      have := natDegree_lt_natDegree hne hR
      omega
    simp only [hR0, derivative_zero, zero_mul, sub_zero, degree_zero, coeff_zero, and_true]
    exact bot_lt_iff_ne_bot.2 (mt degree_eq_bot.1 (pow_ne_zero 2 hP))
  · have h1 := exact_natDegree_le_pred hR
    have h2 := natDegree_derivative_le R
    have h3 := natDegree_derivative_le P
    have h4 : (derivative R * P).natDegree ≤ (derivative R).natDegree + P.natDegree :=
      natDegree_mul_le
    have h5 : (R * derivative P).natDegree ≤ R.natDegree + (derivative P).natDegree :=
      natDegree_mul_le
    have h6 := natDegree_sub_le (derivative R * P) (R * derivative P)
    have hbound : (derivative R * P - R * derivative P).natDegree ≤ 2 * P.natDegree - 2 := by
      have h7 : (derivative R * P).natDegree ≤ 2 * P.natDegree - 2 := by
        by_cases hR' : derivative R = 0
        · simp [hR']
        · have hRn : R.natDegree ≠ 0 := fun h0 => hR' (derivative_of_natDegree_zero h0)
          have := natDegree_derivative_lt hRn
          omega
      have e2 : R.natDegree + (derivative P).natDegree ≤ 2 * P.natDegree - 2 := by
        omega
      have h8 := h5.trans e2
      exact h6.trans (max_le h7 h8)
    refine ⟨degree_lt_degree ?_, coeff_eq_zero_of_natDegree_lt ?_⟩
    · rw [natDegree_pow]; omega
    · omega

theorem res_ratDeriv_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    res p (ratDeriv g) = 0 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hB : g.denom = p ^ poleOrd p g * poleCofactor p g := (exact_split hp hirr g.denom_ne_zero).1
  have hC : ¬ p ∣ poleCofactor p g := (exact_split hp hirr g.denom_ne_zero).2
  have hC0 : poleCofactor p g ≠ 0 := by
    intro h0; apply g.denom_ne_zero; rw [hB, h0, mul_zero]
  obtain ⟨hR0, S, hS⟩ := exact_principalNum_spec hp hirr g
  have hS' := congrArg derivative hS
  simp only [derivative_sub, derivative_mul] at hS'
  have hB' := congrArg derivative hB
  simp only [derivative_mul] at hB'
  have e : algebraMap k[X] (RatFunc k)
        (derivative g.num * g.denom - g.num * derivative g.denom) /
      algebraMap k[X] (RatFunc k) (p ^ (poleOrd p g * 2) * poleCofactor p g ^ 2) =
      ratDeriv g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [ratDeriv_div_aux _ _ g.denom_ne_zero, ← map_pow, hB, pow_mul]
    ring_nf
  have hW : ¬ p ∣ poleCofactor p g ^ 2 := fun hd => hC (hirr.prime.dvd_of_dvd_pow hd)
  obtain ⟨hdeg, hco⟩ := coeff_wronskian_eq_zero_of_degree_lt hR0
  rw [exact_res_eq hp hirr _ (poleCofactor p g ^ 2) (poleOrd p g * 2) (pow_ne_zero 2 hC0) hW
    (derivative (principalNum p g) * p ^ poleOrd p g -
      principalNum p g * derivative (p ^ poleOrd p g)) ?_ ?_ _ e]
  · rw [pow_mul, natDegree_pow, hco]
  · rw [pow_mul]; exact hdeg
  · refine ⟨derivative S * poleCofactor p g - S * derivative (poleCofactor p g), ?_⟩
    rw [pow_mul]
    linear_combination (p ^ poleOrd p g * poleCofactor p g) * hS' + derivative g.num * hB -
      (derivative (p ^ poleOrd p g) * poleCofactor p g +
        p ^ poleOrd p g * derivative (poleCofactor p g)) * hS - g.num * hB'

theorem exact_resInfty_eq (U V : k[X]) (hV : V.Monic) (h : RatFunc k)
    (hh : algebraMap k[X] (RatFunc k) U / algebraMap k[X] (RatFunc k) V = h) :
    resInfty h = -((U %ₘ V).coeff (V.natDegree - 1)) := by
  have cross : h.num * V = U * h.denom := by
    have e1 := (RatFunc.num_div_denom h).trans hh.symm
    rw [div_eq_div_iff (by simpa using h.denom_ne_zero) (by simpa using hV.ne_zero), ← map_mul,
      ← map_mul] at e1
    exact IsFractionRing.injective k[X] (RatFunc k) e1
  have key : ∀ U V D : k[X], V.Monic → D.Monic →
      ((U * D) %ₘ (V * D)).coeff ((V * D).natDegree - 1) = (U %ₘ V).coeff (V.natDegree - 1) := by
    intro U V D hV hD
    have hmod : (U * D) %ₘ (V * D) = (U %ₘ V) * D := by
      refine (div_modByMonic_unique (U /ₘ V) _ (hV.mul hD) ⟨?_, ?_⟩).2
      · linear_combination D * modByMonic_add_div U V
      · exact exact_degree_mul_lt (degree_modByMonic_lt _ hV) hD.ne_zero
    rw [hmod, hV.natDegree_mul hD]
    by_cases hV0 : V.natDegree = 0
    · have : V = 1 := eq_one_of_monic_natDegree_zero hV hV0
      simp [this]
    · have hle := exact_natDegree_le_pred (degree_modByMonic_lt U hV)
      have hidx : V.natDegree + D.natDegree - 1 = (V.natDegree - 1) + D.natDegree := by omega
      rw [hidx, coeff_mul_add_eq_of_natDegree_le hle le_rfl, hD.coeff_natDegree, mul_one]
  unfold resInfty
  congr 1
  rw [← key h.num h.denom V (RatFunc.monic_denom h) hV,
    ← key U V h.denom hV (RatFunc.monic_denom h), cross, mul_comm h.denom V]

theorem resInfty_ratDeriv_thm (g : RatFunc k) : resInfty (ratDeriv g) = 0 := by
  have hB : g.denom.Monic := RatFunc.monic_denom g
  have hdiv := modByMonic_add_div g.num g.denom
  have hdiv' := congrArg derivative hdiv
  simp only [derivative_add, derivative_mul] at hdiv'
  have e : algebraMap k[X] (RatFunc k)
        (derivative g.num * g.denom - g.num * derivative g.denom) /
      algebraMap k[X] (RatFunc k) (g.denom ^ 2) = ratDeriv g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [ratDeriv_div_aux _ _ g.denom_ne_zero, map_pow]
  rw [exact_resInfty_eq _ _ (hB.pow 2) _ e]
  obtain ⟨hdeg, hco⟩ := coeff_wronskian_eq_zero_of_degree_lt (degree_modByMonic_lt g.num hB)
  have hmod : (derivative g.num * g.denom - g.num * derivative g.denom) %ₘ g.denom ^ 2 =
      derivative (g.num %ₘ g.denom) * g.denom - (g.num %ₘ g.denom) * derivative g.denom := by
    refine (div_modByMonic_unique (derivative (g.num /ₘ g.denom)) _ (hB.pow 2) ⟨?_, hdeg⟩).2
    linear_combination g.denom * hdiv' - derivative g.denom * hdiv
  rw [hmod, natDegree_pow, hco, neg_zero]

theorem exact_mul_deriv_pow (p : k[X]) (n : ℕ) :
    p * derivative (p ^ n) = C (n : k) * derivative p * p ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ]
    push_cast
    ring

theorem res_dlog_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) {g : RatFunc k}
    (hg : g ≠ 0) : res p (ratDeriv g / g) = (p.natDegree : k) * (ordAt p g : k) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hA0 : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have nz : ∀ q : k[X], q ≠ 0 → algebraMap k[X] (RatFunc k) q ≠ 0 :=
    fun q hq => (map_ne_zero_iff _ inj).2 hq
  obtain ⟨hA, hA1⟩ := exact_split hp hirr hA0
  obtain ⟨hB, hB1⟩ := exact_split hp hirr g.denom_ne_zero
  set a := (UniqueFactorizationMonoid.normalizedFactors g.num).count p with ha
  set b := (UniqueFactorizationMonoid.normalizedFactors g.denom).count p with hb
  set A₁ := g.num /ₘ p ^ a with hA₁
  set B₁ := g.denom /ₘ p ^ b with hB₁
  have hA₁0 : A₁ ≠ 0 := by intro h0; apply hA0; rw [hA, h0, mul_zero]
  have hB₁0 : B₁ ≠ 0 := by intro h0; apply g.denom_ne_zero; rw [hB, h0, mul_zero]
  have hW : ¬ p ∣ A₁ * B₁ := fun hd => (hirr.prime.dvd_or_dvd hd).elim hA1 hB1
  have hpa := exact_mul_deriv_pow p a
  have hpb := exact_mul_deriv_pow p b
  have e : algebraMap k[X] (RatFunc k) ((C (a : k) - C (b : k)) * derivative p * (A₁ * B₁) +
        p * (derivative A₁ * B₁ - A₁ * derivative B₁)) /
      algebraMap k[X] (RatFunc k) (p ^ 1 * (A₁ * B₁)) = ratDeriv g / g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [ratDeriv_div_aux _ _ g.denom_ne_zero, div_div_div_eq,
      div_eq_div_iff (nz _ (mul_ne_zero (pow_ne_zero _ hp0) (mul_ne_zero hA₁0 hB₁0)))
        (mul_ne_zero (pow_ne_zero 2 (nz _ g.denom_ne_zero)) (nz _ hA0))]
    simp only [← map_pow, ← map_mul]
    congr 1
    rw [hA, hB]
    simp only [derivative_mul]
    linear_combination (-(p ^ b * B₁ * A₁ * B₁ * A₁ * p ^ b * B₁)) * hpa +
      (p ^ b * B₁ * A₁ * B₁ * p ^ a * A₁ * B₁) * hpb
  have hd1 : 1 ≤ p.natDegree := Irreducible.natDegree_pos hirr
  have hR : (C ((a : k) - (b : k)) * derivative p).degree < (p ^ 1).degree := by
    rw [pow_one]
    apply degree_lt_degree
    have h1 := natDegree_C_mul_le ((a : k) - (b : k)) (derivative p)
    have h2 := natDegree_derivative_lt (p := p) (by omega)
    omega
  rw [← e, exact_res_eq hp hirr _ (A₁ * B₁) 1 (mul_ne_zero hA₁0 hB₁0) hW
    (C ((a : k) - (b : k)) * derivative p) hR ⟨derivative A₁ * B₁ - A₁ * derivative B₁, by
      rw [C_sub]; ring⟩ _ rfl]
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d + 1 := ⟨p.natDegree - 1, by omega⟩
  rw [pow_one, coeff_C_mul, coeff_derivative, hd, Nat.add_sub_cancel, ← hd, hp.coeff_natDegree]
  unfold ordAt
  rw [hd]
  push_cast
  ring

theorem exact_coeff_deriv_mul {P Q : k[X]} (hP : P.Monic) (hQ : Q.Monic) :
    (derivative P * Q).natDegree ≤ P.natDegree + Q.natDegree - 1 ∧
      (derivative P * Q).coeff (P.natDegree + Q.natDegree - 1) = P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · have : P = 1 := eq_one_of_monic_natDegree_zero hP h0
    simp [this]
  · have h1 := natDegree_derivative_le P
    refine ⟨natDegree_mul_le.trans (by omega), ?_⟩
    have hidx : P.natDegree + Q.natDegree - 1 = (P.natDegree - 1) + Q.natDegree := by omega
    rw [hidx, coeff_mul_add_eq_of_natDegree_le h1 le_rfl, hQ.coeff_natDegree, mul_one,
      coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0), hP.coeff_natDegree,
      one_mul]
    have : P.natDegree - 1 + 1 = P.natDegree := by omega
    exact_mod_cast this

theorem resInfty_dlog_thm {g : RatFunc k} (hg : g ≠ 0) :
    resInfty (ratDeriv g / g) = ((g.denom.natDegree : ℤ) - (g.num.natDegree : ℤ) : ℤ) := by
  have hA0 : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have nz : ∀ q : k[X], q ≠ 0 → algebraMap k[X] (RatFunc k) q ≠ 0 :=
    fun q hq => (map_ne_zero_iff _ inj).2 hq
  have hc : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA0
  have hA₀m : (g.num * C g.num.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hA0
  set A₀ := g.num * C g.num.leadingCoeff⁻¹ with hA₀
  have hA : g.num = A₀ * C g.num.leadingCoeff := by
    rw [hA₀, mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one]
  have hB : g.denom.Monic := RatFunc.monic_denom g
  have hdA : A₀.natDegree = g.num.natDegree := natDegree_mul_C (inv_ne_zero hc)
  have e : algebraMap k[X] (RatFunc k) (derivative A₀ * g.denom - derivative g.denom * A₀) /
      algebraMap k[X] (RatFunc k) (A₀ * g.denom) = ratDeriv g / g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [ratDeriv_div_aux _ _ g.denom_ne_zero, div_div_div_eq,
      div_eq_div_iff (nz _ (mul_ne_zero hA₀m.ne_zero g.denom_ne_zero))
        (mul_ne_zero (pow_ne_zero 2 (nz _ g.denom_ne_zero)) (nz _ hA0))]
    simp only [← map_pow, ← map_mul]
    congr 1
    rw [hA]
    simp only [derivative_mul, derivative_C, mul_zero, add_zero]
    ring
  rw [← e, exact_resInfty_eq _ _ (hA₀m.mul hB) _ rfl, hA₀m.natDegree_mul hB, ← hdA]
  obtain ⟨d1, c1⟩ := exact_coeff_deriv_mul hA₀m hB
  obtain ⟨d2, c2⟩ := exact_coeff_deriv_mul hB hA₀m
  rw [add_comm g.denom.natDegree] at d2 c2
  by_cases hs : A₀.natDegree + g.denom.natDegree = 0
  · have h1 : A₀ = 1 := eq_one_of_monic_natDegree_zero hA₀m (by omega)
    have h2 : g.denom = 1 := eq_one_of_monic_natDegree_zero hB (by omega)
    rw [h1, h2]
    simp
  · have hmod : (derivative A₀ * g.denom - derivative g.denom * A₀) %ₘ (A₀ * g.denom) =
        derivative A₀ * g.denom - derivative g.denom * A₀ := by
      rw [modByMonic_eq_self_iff (hA₀m.mul hB)]
      apply degree_lt_degree
      rw [hA₀m.natDegree_mul hB]
      have := natDegree_sub_le (derivative A₀ * g.denom) (derivative g.denom * A₀)
      omega
    rw [hmod, coeff_sub, c1, c2]
    push_cast
    ring

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
