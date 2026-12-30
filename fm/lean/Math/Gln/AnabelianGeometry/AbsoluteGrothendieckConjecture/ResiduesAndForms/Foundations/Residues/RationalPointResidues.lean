import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalDerivative

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem local_exists_frac (g : RatFunc k) : ∃ A B : k[X], B ≠ 0 ∧
    g = algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B :=
  ⟨g.num, g.denom, g.denom_ne_zero, (RatFunc.num_div_denom g).symm⟩

theorem local_algebraMap_ne_zero {B : k[X]} (hB : B ≠ 0) :
    algebraMap k[X] (RatFunc k) B ≠ 0 := by
  simpa using hB

theorem ratDeriv_algebraMap_thm (f : k[X]) :
    ratDeriv (algebraMap k[X] (RatFunc k) f) = algebraMap k[X] (RatFunc k) (derivative f) := by
  have h := ratDeriv_div_aux f 1 one_ne_zero
  simpa using h

theorem ratDeriv_add_thm (g h : RatFunc k) : ratDeriv (g + h) = ratDeriv g + ratDeriv h := by
  obtain ⟨A, B, hB, rfl⟩ := local_exists_frac g
  obtain ⟨C', D, hD, rfl⟩ := local_exists_frac h
  have hB' := local_algebraMap_ne_zero hB
  have hD' := local_algebraMap_ne_zero hD
  have e : algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B +
      algebraMap k[X] (RatFunc k) C' / algebraMap k[X] (RatFunc k) D =
      algebraMap k[X] (RatFunc k) (A * D + C' * B) / algebraMap k[X] (RatFunc k) (B * D) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [e, ratDeriv_div_aux _ _ (mul_ne_zero hB hD), ratDeriv_div_aux _ _ hB,
    ratDeriv_div_aux _ _ hD]
  simp only [map_add, map_sub, map_mul, derivative_mul]
  field_simp
  ring

theorem ratDeriv_mul_thm (g h : RatFunc k) :
    ratDeriv (g * h) = ratDeriv g * h + g * ratDeriv h := by
  obtain ⟨A, B, hB, rfl⟩ := local_exists_frac g
  obtain ⟨C', D, hD, rfl⟩ := local_exists_frac h
  have hB' := local_algebraMap_ne_zero hB
  have hD' := local_algebraMap_ne_zero hD
  have e : algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B *
      (algebraMap k[X] (RatFunc k) C' / algebraMap k[X] (RatFunc k) D) =
      algebraMap k[X] (RatFunc k) (A * C') / algebraMap k[X] (RatFunc k) (B * D) := by
    rw [map_mul, map_mul]
    field_simp
  rw [e, ratDeriv_div_aux _ _ (mul_ne_zero hB hD), ratDeriv_div_aux _ _ hB,
    ratDeriv_div_aux _ _ hD]
  simp only [map_add, map_sub, map_mul, derivative_mul]
  field_simp
  ring

theorem local_pow_poleOrd_dvd {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    p ^ poleOrd p g ∣ g.denom := by
  apply pow_dvd_of_le_emultiplicity
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr g.denom_ne_zero, hp.normalize_eq_self]
  rfl

theorem local_denom_eq {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    g.denom = p ^ poleOrd p g * poleCofactor p g := by
  have h1 := modByMonic_add_div g.denom (p ^ poleOrd p g)
  rw [(modByMonic_eq_zero_iff_dvd (hp.pow _)).2 (local_pow_poleOrd_dvd hp hirr g), zero_add] at h1
  exact h1.symm

theorem local_not_dvd_poleCofactor {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : ¬ p ∣ poleCofactor p g := by
  intro hdvd
  have h1 : p ^ (poleOrd p g + 1) ∣ g.denom := by
    rw [local_denom_eq hp hirr g, pow_succ]
    exact mul_dvd_mul_left _ hdvd
  have h2 := le_emultiplicity_of_pow_dvd h1
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr g.denom_ne_zero, hp.normalize_eq_self] at h2
  have h3 : ((poleOrd p g + 1 : ℕ) : ℕ∞) ≤ (poleOrd p g : ℕ∞) := by
    simpa [poleOrd] using h2
  have h4 := (Nat.cast_le (α := ℕ∞)).1 h3
  omega

theorem local_exists_principalNum {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : ∃ R : k[X], IsPrincipalNum p g R := by
  have hcop : IsCoprime (p ^ poleOrd p g) (poleCofactor p g) :=
    ((hirr.coprime_iff_not_dvd).2 (local_not_dvd_poleCofactor hp hirr g)).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hm := hp.pow (poleOrd p g)
  refine ⟨(g.num * v) %ₘ p ^ poleOrd p g, degree_modByMonic_lt _ hm, ?_⟩
  have h1 := modByMonic_add_div (g.num * v) (p ^ poleOrd p g)
  refine ⟨g.num * u + (g.num * v /ₘ p ^ poleOrd p g) * poleCofactor p g, ?_⟩
  linear_combination (-(g.num)) * huv - poleCofactor p g * h1

theorem local_principalNum_spec {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : IsPrincipalNum p g (principalNum p g) := by
  have h := local_exists_principalNum hp hirr g
  unfold principalNum
  rw [dif_pos h]
  exact h.choose_spec

theorem local_taylor_coeff_of_natDegree_le (a : k) (R : k[X]) {d : ℕ} (hd : R.natDegree ≤ d) :
    (taylor a R).coeff d = R.coeff d := by
  rw [taylor_coeff]
  have h0 : (hasseDeriv d R).natDegree = 0 := by
    have := natDegree_hasseDeriv_le R d
    omega
  rw [eq_C_of_natDegree_eq_zero h0, eval_C, hasseDeriv_coeff]
  simp

theorem res_X_sub_C_div_pow_thm (a : k) (h : k[X]) {m : ℕ} (hm : 1 ≤ m) :
    res (X - C a) (algebraMap k[X] (RatFunc k) h / algebraMap k[X] (RatFunc k) ((X - C a) ^ m)) =
      (hasseDeriv (m - 1) h).eval a := by
  set p : k[X] := X - C a with hpdef
  have hp : p.Monic := monic_X_sub_C a
  have hirr : Irreducible p := irreducible_X_sub_C a
  set g : RatFunc k := algebraMap k[X] (RatFunc k) h / algebraMap k[X] (RatFunc k) (p ^ m)
    with hg
  set n := poleOrd p g with hn
  set Cf := poleCofactor p g with hCf
  set R := principalNum p g with hR
  have hden : g.denom = p ^ n * Cf := local_denom_eq hp hirr g
  have hnd : ¬ p ∣ Cf := local_not_dvd_poleCofactor hp hirr g
  obtain ⟨hdeg, Q, hQ⟩ := local_principalNum_spec hp hirr g
  rw [← hn, ← hCf, ← hR] at hQ
  rw [← hn, ← hR] at hdeg
  have hpm : p ^ m ≠ 0 := (hp.pow m).ne_zero
  have hkey : g.num * p ^ m = h * g.denom := by
    have h1 : algebraMap k[X] (RatFunc k) g.num / algebraMap k[X] (RatFunc k) g.denom =
        algebraMap k[X] (RatFunc k) h / algebraMap k[X] (RatFunc k) (p ^ m) := by
      rw [RatFunc.num_div_denom]
    rw [div_eq_div_iff (local_algebraMap_ne_zero g.denom_ne_zero)
      (local_algebraMap_ne_zero hpm)] at h1
    exact IsFractionRing.injective k[X] (RatFunc k) (by simpa [map_mul] using h1)
  have hdvd1 : p ^ (n + m) ∣ Cf * (R * p ^ m - h * p ^ n) := by
    refine ⟨-Q, ?_⟩
    rw [hden] at hkey
    linear_combination (-(p ^ m)) * hQ + hkey
  have hcop : IsCoprime (p ^ (n + m)) Cf := ((hirr.coprime_iff_not_dvd).2 hnd).pow_left
  obtain ⟨E, hE⟩ := hcop.dvd_of_dvd_mul_left hdvd1
  have hT := congrArg (fun f => (taylor a f).coeff (n + m - 1)) hE
  simp only [map_sub, taylor_mul, taylor_pow, hpdef, taylor_X, taylor_C, add_sub_cancel_right, coeff_sub,
    coeff_mul_X_pow', coeff_X_pow_mul'] at hT
  have hm1 : n ≤ n + m - 1 := by omega
  have hm2 : ¬ n + m ≤ n + m - 1 := by omega
  rw [if_pos hm1, if_neg hm2] at hT
  have hmm : n + m - 1 - n = m - 1 := by omega
  rw [hmm] at hT
  rw [← taylor_coeff]
  unfold res
  rw [← hn, ← hR, hp.natDegree_pow, natDegree_X_sub_C, mul_one]
  by_cases hR0 : R = 0
  · rw [hR0] at hT ⊢
    simp at hT
    simp [hT]
  · have hlt := natDegree_lt_natDegree hR0 hdeg
    rw [hp.natDegree_pow, natDegree_X_sub_C, mul_one] at hlt
    have hm3 : m ≤ n + m - 1 := by omega
    rw [if_pos hm3] at hT
    have hmm2 : n + m - 1 - m = n - 1 := by omega
    rw [hmm2, local_taylor_coeff_of_natDegree_le a R (by omega)] at hT
    linear_combination hT

theorem res_X_sub_C_inv_thm (a : k) :
    res (X - C a) (algebraMap k[X] (RatFunc k) (X - C a))⁻¹ = 1 := by
  have h := res_X_sub_C_div_pow_thm (k := k) a 1 (le_refl 1)
  simp only [map_one, pow_one, one_div] at h
  rw [h]
  simp

end RatFun

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
