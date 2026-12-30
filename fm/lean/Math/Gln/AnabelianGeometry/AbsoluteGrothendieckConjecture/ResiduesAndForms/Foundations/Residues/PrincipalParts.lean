import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem principal_alg_ne_zero {B : k[X]} (hB : B ≠ 0) :
    algebraMap k[X] (RatFunc k) B ≠ 0 := by
  simpa using hB

theorem principal_coeff_mul_monic {Q₁ Q₂ R : k[X]} (h₁ : Q₁.Monic) (h₂ : Q₂.Monic)
    (hR : R.degree < Q₁.degree) :
    (R * Q₂).coeff ((Q₁ * Q₂).natDegree - 1) = R.coeff (Q₁.natDegree - 1) := by
  by_cases hR0 : R = 0
  · simp [hR0]
  have hlt : R.natDegree < Q₁.natDegree := natDegree_lt_natDegree hR0 hR
  rw [h₁.natDegree_mul h₂]
  have e : Q₁.natDegree + Q₂.natDegree - 1 = (Q₁.natDegree - 1) + Q₂.natDegree := by omega
  rw [e, coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl, h₂.coeff_natDegree, mul_one]

theorem principal_degree_mul_lt {Q₁ Q₂ R : k[X]} (h₂ : Q₂ ≠ 0) (hR : R.degree < Q₁.degree) :
    (R * Q₂).degree < (Q₁ * Q₂).degree := by
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_right (by simpa using h₂) hR

theorem principal_mul_two {a b c d : RatFunc k} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b + c / d) * (b * d) = a * d + c * b := by
  rw [add_mul, show a / b * (b * d) = a * d by rw [← mul_assoc, div_mul_cancel₀ a hb],
    show c / d * (b * d) = c * b by rw [mul_comm b d, ← mul_assoc, div_mul_cancel₀ c hd]]

theorem principal_pow_dvd_denom {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : p ^ poleOrd p g ∣ g.denom := by
  have h := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr g.denom_ne_zero
  rw [hp.normalize_eq_self] at h
  unfold poleOrd
  exact pow_dvd_of_le_emultiplicity (le_of_eq (by rw [h]))

theorem principal_denom_eq {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    g.denom = p ^ poleOrd p g * poleCofactor p g := by
  have h := modByMonic_add_div g.denom (p ^ poleOrd p g)
  rw [(modByMonic_eq_zero_iff_dvd (hp.pow _)).2 (principal_pow_dvd_denom hp hirr g),
    zero_add] at h
  rw [poleCofactor]
  exact h.symm

theorem principal_not_dvd_cofactor {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : ¬ p ∣ poleCofactor p g := by
  intro hd
  have h1 : p ^ (poleOrd p g + 1) ∣ g.denom := by
    rw [principal_denom_eq hp hirr g, pow_succ]
    exact mul_dvd_mul_left _ hd
  have h := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr g.denom_ne_zero
  rw [hp.normalize_eq_self] at h
  have h2 := le_emultiplicity_of_pow_dvd h1
  rw [h] at h2
  unfold poleOrd at h2
  norm_cast at h2
  omega

theorem principal_cofactor_ne_zero {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : poleCofactor p g ≠ 0 := by
  intro h0
  exact principal_not_dvd_cofactor hp hirr g (h0 ▸ dvd_zero p)

theorem principal_isCoprime {p : k[X]} (hirr : Irreducible p) {C : k[X]} (hC : ¬ p ∣ C)
    (n : ℕ) : IsCoprime (p ^ n) C :=
  ((hirr.coprime_iff_not_dvd).2 hC).pow_left

theorem principal_unique {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k)
    {R S : k[X]} (hR : IsPrincipalNum p g R) (hS : IsPrincipalNum p g S) : R = S := by
  have hd : p ^ poleOrd p g ∣ (R - S) * poleCofactor p g := by
    have := dvd_sub hS.2 hR.2
    convert this using 1
    ring
  have hd' := (principal_isCoprime hirr (principal_not_dvd_cofactor hp hirr g) _).dvd_of_dvd_mul_right hd
  have hdeg : (R - S).degree < (p ^ poleOrd p g).degree :=
    (degree_sub_le _ _).trans_lt (max_lt hR.1 hS.1)
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hd' hdeg)

theorem existsUnique_principalNum_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) : ∃! R : k[X], IsPrincipalNum p g R := by
  obtain ⟨a, b, hab⟩ := principal_isCoprime hirr (principal_not_dvd_cofactor hp hirr g) (poleOrd p g)
  have hex : IsPrincipalNum p g ((g.num * b) %ₘ p ^ poleOrd p g) := by
    refine ⟨degree_modByMonic_lt _ (hp.pow _), ?_⟩
    have hq := modByMonic_add_div (g.num * b) (p ^ poleOrd p g)
    have e : (g.num * b) %ₘ p ^ poleOrd p g =
        g.num * b - p ^ poleOrd p g * (g.num * b /ₘ p ^ poleOrd p g) := by
      rw [eq_sub_iff_add_eq]; exact hq
    refine ⟨g.num * a + (g.num * b /ₘ p ^ poleOrd p g) * poleCofactor p g, ?_⟩
    rw [e]
    linear_combination (-g.num) * hab
  exact ⟨_, hex, fun R hR => principal_unique hp hirr g hR hex⟩

theorem principalNum_spec_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    IsPrincipalNum p g (principalNum p g) := by
  have h := (existsUnique_principalNum_thm hp hirr g).exists
  unfold principalNum
  rw [dif_pos h]
  exact h.choose_spec

theorem eq_principal_add_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    ∃ S : k[X], g = algebraMap k[X] (RatFunc k) (principalNum p g) /
        algebraMap k[X] (RatFunc k) (p ^ poleOrd p g) +
      algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) (poleCofactor p g) := by
  obtain ⟨S, hS⟩ := (principalNum_spec_thm hp hirr g).2
  refine ⟨S, ?_⟩
  have hB := principal_denom_eq hp hirr g
  have hq : algebraMap k[X] (RatFunc k) (p ^ poleOrd p g) ≠ 0 :=
    principal_alg_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hC : algebraMap k[X] (RatFunc k) (poleCofactor p g) ≠ 0 :=
    principal_alg_ne_zero (principal_cofactor_ne_zero hp hirr g)
  apply mul_right_cancel₀ (mul_ne_zero hq hC)
  rw [principal_mul_two hq hC]
  have hg : g * algebraMap k[X] (RatFunc k) g.denom = algebraMap k[X] (RatFunc k) g.num := by
    exact ((div_eq_iff (principal_alg_ne_zero g.denom_ne_zero)).1 (RatFunc.num_div_denom g)).symm
  rw [← map_mul, ← hB, hg, ← map_mul, ← map_mul, ← map_add]
  congr 1
  linear_combination hS

theorem res_eq_zero_of_not_dvd_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (g : RatFunc k) (h : ¬ p ∣ g.denom) : res p g = 0 := by
  have hm : poleOrd p g = 0 := by
    unfold poleOrd
    rw [Multiset.count_eq_zero]
    exact fun hmem => h (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
  have hR := (principalNum_spec_thm hp hirr g).1
  rw [hm, pow_zero] at hR
  have h0 : principalNum p g = 0 := eq_zero_of_dvd_of_degree_lt (one_dvd _) hR
  unfold res
  rw [h0, coeff_zero]

theorem principal_res_eq {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k)
    (n : ℕ) (R S C : k[X]) (hC : ¬ p ∣ C) (hR : R.degree < (p ^ n).degree)
    (hg : g = algebraMap k[X] (RatFunc k) R / algebraMap k[X] (RatFunc k) (p ^ n) +
      algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) C) :
    res p g = R.coeff ((p ^ n).natDegree - 1) := by
  obtain ⟨S₀, hg₀⟩ := eq_principal_add_thm hp hirr g
  have hR₀ := (principalNum_spec_thm hp hirr g).1
  have hC₀ := principal_not_dvd_cofactor hp hirr g
  have hres : res p g = (principalNum p g).coeff ((p ^ poleOrd p g).natDegree - 1) := rfl
  rw [hres]
  set R₀ := principalNum p g with hR₀def
  set C₀ := poleCofactor p g
  set q₀ := p ^ poleOrd p g with hq₀def
  set q := p ^ n with hqdef
  have hCne : C ≠ 0 := fun h0 => hC (h0 ▸ dvd_zero p)
  have hC₀ne : C₀ ≠ 0 := fun h0 => hC₀ (h0 ▸ dvd_zero p)
  have hqm : q.Monic := hp.pow n
  have hq₀m : q₀.Monic := hp.pow _
  have hqa := principal_alg_ne_zero hqm.ne_zero
  have hq₀a := principal_alg_ne_zero hq₀m.ne_zero
  have hCa := principal_alg_ne_zero hCne
  have hC₀a := principal_alg_ne_zero hC₀ne
  have e₁ : g * (algebraMap k[X] (RatFunc k) q * algebraMap k[X] (RatFunc k) C) =
      algebraMap k[X] (RatFunc k) R * algebraMap k[X] (RatFunc k) C +
        algebraMap k[X] (RatFunc k) S * algebraMap k[X] (RatFunc k) q := by
    rw [hg]; exact principal_mul_two hqa hCa
  have e₂ : g * (algebraMap k[X] (RatFunc k) q₀ * algebraMap k[X] (RatFunc k) C₀) =
      algebraMap k[X] (RatFunc k) R₀ * algebraMap k[X] (RatFunc k) C₀ +
        algebraMap k[X] (RatFunc k) S₀ * algebraMap k[X] (RatFunc k) q₀ := by
    conv_lhs => rw [hg₀]
    exact principal_mul_two hq₀a hC₀a
  have hid : (R * C + S * q) * (q₀ * C₀) = (R₀ * C₀ + S₀ * q₀) * (q * C) := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simp only [map_mul, map_add]
    rw [← e₁, ← e₂]
    ring
  have hdvd : q * q₀ ∣ (R * q₀ - R₀ * q) * (C * C₀) :=
    ⟨S₀ * C - S * C₀, by linear_combination hid⟩
  have hcop : IsCoprime (q * q₀) (C * C₀) := by
    have hpc : ¬ p ∣ C * C₀ := fun h => (hirr.prime.dvd_or_dvd h).elim hC hC₀
    have := principal_isCoprime hirr hpc (n + poleOrd p g)
    rwa [pow_add] at this
  have hd' := hcop.dvd_of_dvd_mul_right hdvd
  have hdeg : (R * q₀ - R₀ * q).degree < (q * q₀).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact principal_degree_mul_lt hq₀m.ne_zero hR
    · rw [mul_comm q q₀]; exact principal_degree_mul_lt hqm.ne_zero hR₀
  have heq : R * q₀ = R₀ * q := sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hd' hdeg)
  have c₁ := principal_coeff_mul_monic hqm hq₀m hR
  have c₂ := principal_coeff_mul_monic hq₀m hqm hR₀
  rw [heq, mul_comm q q₀, c₂] at c₁
  exact c₁

theorem principal_res_zero {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    res p (0 : RatFunc k) = 0 :=
  res_eq_zero_of_not_dvd_thm hp hirr 0
    (by rw [RatFunc.denom_zero]; exact fun h => hirr.not_isUnit (isUnit_of_dvd_one h))

theorem principal_res_add {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g h : RatFunc k) :
    res p (g + h) = res p g + res p h := by
  obtain ⟨S₁, h₁⟩ := eq_principal_add_thm hp hirr g
  obtain ⟨S₂, h₂⟩ := eq_principal_add_thm hp hirr h
  have hR₁ := (principalNum_spec_thm hp hirr g).1
  have hR₂ := (principalNum_spec_thm hp hirr h).1
  have hC₁ := principal_not_dvd_cofactor hp hirr g
  have hC₂ := principal_not_dvd_cofactor hp hirr h
  have r₁ : res p g = (principalNum p g).coeff ((p ^ poleOrd p g).natDegree - 1) := rfl
  have r₂ : res p h = (principalNum p h).coeff ((p ^ poleOrd p h).natDegree - 1) := rfl
  rw [r₁, r₂]
  set R₁ := principalNum p g
  set R₂ := principalNum p h
  set C₁ := poleCofactor p g
  set C₂ := poleCofactor p h
  set m₁ := poleOrd p g
  set m₂ := poleOrd p h
  have hm₁ : (p ^ m₁).Monic := hp.pow _
  have hm₂ : (p ^ m₂).Monic := hp.pow _
  have hC₁a := principal_alg_ne_zero (fun h0 : C₁ = 0 => hC₁ (h0 ▸ dvd_zero p))
  have hC₂a := principal_alg_ne_zero (fun h0 : C₂ = 0 => hC₂ (h0 ▸ dvd_zero p))
  have hq₁a := principal_alg_ne_zero hm₁.ne_zero
  have hq₂a := principal_alg_ne_zero hm₂.ne_zero
  have hsum : g + h = algebraMap k[X] (RatFunc k) (R₁ * p ^ m₂ + p ^ m₁ * R₂) /
        algebraMap k[X] (RatFunc k) (p ^ (m₁ + m₂)) +
      algebraMap k[X] (RatFunc k) (S₁ * C₂ + C₁ * S₂) /
        algebraMap k[X] (RatFunc k) (C₁ * C₂) := by
    rw [pow_add]
    conv_lhs => rw [h₁, h₂]
    rw [add_add_add_comm, div_add_div _ _ hq₁a hq₂a, div_add_div _ _ hC₁a hC₂a]
    simp only [map_add, map_mul]
  have hnd : ¬ p ∣ C₁ * C₂ := fun hd => (hirr.prime.dvd_or_dvd hd).elim hC₁ hC₂
  have hdeg : (R₁ * p ^ m₂ + p ^ m₁ * R₂).degree < (p ^ (m₁ + m₂)).degree := by
    rw [pow_add]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact principal_degree_mul_lt hm₂.ne_zero hR₁
    · rw [mul_comm (p ^ m₁) R₂, mul_comm (p ^ m₁) (p ^ m₂)]
      exact principal_degree_mul_lt hm₁.ne_zero hR₂
  rw [principal_res_eq hp hirr (g + h) (m₁ + m₂) _ _ (C₁ * C₂) hnd hdeg hsum, coeff_add, pow_add,
    principal_coeff_mul_monic hm₁ hm₂ hR₁, mul_comm (p ^ m₁) R₂, mul_comm (p ^ m₁) (p ^ m₂),
    principal_coeff_mul_monic hm₂ hm₁ hR₂]

theorem principal_res_smul {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (c : k)
    (g : RatFunc k) : res p (c • g) = c * res p g := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_mul]; exact principal_res_zero hp hirr
  obtain ⟨S, hS⟩ := eq_principal_add_thm hp hirr g
  have hR := (principalNum_spec_thm hp hirr g).1
  have hsm : c • g = algebraMap k[X] (RatFunc k) (Polynomial.C c * principalNum p g) /
        algebraMap k[X] (RatFunc k) (p ^ poleOrd p g) +
      algebraMap k[X] (RatFunc k) (Polynomial.C c * S) /
        algebraMap k[X] (RatFunc k) (poleCofactor p g) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] (RatFunc k), algebraMap_eq]
    conv_lhs => rw [hS]
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul]
  rw [principal_res_eq hp hirr (c • g) (poleOrd p g) _ _ _ (principal_not_dvd_cofactor hp hirr g)
    (by rwa [degree_C_mul hc]) hsm, coeff_C_mul]
  rfl

theorem principal_res_neg {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    res p (-g) = -res p g := by
  have h := principal_res_smul hp hirr (-1) g
  rwa [neg_one_smul, neg_one_mul] at h

theorem principal_res_sub {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g h : RatFunc k) :
    res p (g - h) = res p g - res p h := by
  have e := principal_res_add hp hirr (g - h) h
  rw [sub_add_cancel] at e
  rw [e]; ring

theorem principal_eq_divByMonic_add (g : RatFunc k) :
    g = algebraMap k[X] (RatFunc k) (g.num /ₘ g.denom) +
      algebraMap k[X] (RatFunc k) (g.num %ₘ g.denom) / algebraMap k[X] (RatFunc k) g.denom := by
  have hD := principal_alg_ne_zero g.denom_ne_zero
  have hg : g * algebraMap k[X] (RatFunc k) g.denom = algebraMap k[X] (RatFunc k) g.num :=
    ((div_eq_iff hD).1 (RatFunc.num_div_denom g)).symm
  have e := modByMonic_add_div g.num g.denom
  apply mul_right_cancel₀ hD
  rw [add_mul, div_mul_cancel₀ _ hD, hg]
  conv_lhs => rw [← e]
  simp only [map_add, map_mul]
  ring

theorem principal_resInfty_eq (g : RatFunc k) (Q r B : k[X]) (hB : B.Monic)
    (hr : r.degree < B.degree)
    (hg : g = algebraMap k[X] (RatFunc k) Q +
      algebraMap k[X] (RatFunc k) r / algebraMap k[X] (RatFunc k) B) :
    resInfty g = -(r.coeff (B.natDegree - 1)) := by
  have h₀ := principal_eq_divByMonic_add g
  have hres : resInfty g = -((g.num %ₘ g.denom).coeff (g.denom.natDegree - 1)) := rfl
  rw [hres]
  have hD : g.denom.Monic := RatFunc.monic_denom g
  have hr₀ : (g.num %ₘ g.denom).degree < g.denom.degree := degree_modByMonic_lt _ hD
  set D := g.denom
  set r₀ := g.num %ₘ D
  set Q₀ := g.num /ₘ D
  have hDa := principal_alg_ne_zero hD.ne_zero
  have hBa := principal_alg_ne_zero hB.ne_zero
  have e₁ : g * algebraMap k[X] (RatFunc k) B = algebraMap k[X] (RatFunc k) Q *
      algebraMap k[X] (RatFunc k) B + algebraMap k[X] (RatFunc k) r := by
    rw [hg, add_mul, div_mul_cancel₀ _ hBa]
  have e₂ : g * algebraMap k[X] (RatFunc k) D = algebraMap k[X] (RatFunc k) Q₀ *
      algebraMap k[X] (RatFunc k) D + algebraMap k[X] (RatFunc k) r₀ := by
    conv_lhs => rw [h₀]
    rw [add_mul, div_mul_cancel₀ _ hDa]
  have hid : (Q * B + r) * D = (Q₀ * D + r₀) * B := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simp only [map_mul, map_add]
    rw [← e₁, ← e₂]
    ring
  have hdvd : B * D ∣ r₀ * B - r * D := ⟨Q - Q₀, by linear_combination -hid⟩
  have hdeg : (r₀ * B - r * D).degree < (B * D).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [mul_comm B D]; exact principal_degree_mul_lt hB.ne_zero hr₀
    · exact principal_degree_mul_lt hD.ne_zero hr
  have heq : r₀ * B = r * D := sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hdvd hdeg)
  have c₁ := principal_coeff_mul_monic hD hB hr₀
  have c₂ := principal_coeff_mul_monic hB hD hr
  rw [heq, mul_comm D B, c₂] at c₁
  rw [← c₁]

theorem principal_resInfty_zero : resInfty (0 : RatFunc k) = 0 := by
  simp [resInfty]

theorem principal_resInfty_add (g h : RatFunc k) :
    resInfty (g + h) = resInfty g + resInfty h := by
  have h₁ := principal_eq_divByMonic_add g
  have h₂ := principal_eq_divByMonic_add h
  have hD₁ := RatFunc.monic_denom g
  have hD₂ := RatFunc.monic_denom h
  have r₁ := degree_modByMonic_lt g.num hD₁
  have r₂ := degree_modByMonic_lt h.num hD₂
  have e₁ : resInfty g = -((g.num %ₘ g.denom).coeff (g.denom.natDegree - 1)) := rfl
  have e₂ : resInfty h = -((h.num %ₘ h.denom).coeff (h.denom.natDegree - 1)) := rfl
  rw [e₁, e₂]
  set D₁ := g.denom
  set D₂ := h.denom
  set a₁ := g.num %ₘ D₁
  set a₂ := h.num %ₘ D₂
  set Q₁ := g.num /ₘ D₁
  set Q₂ := h.num /ₘ D₂
  have hD₁a := principal_alg_ne_zero hD₁.ne_zero
  have hD₂a := principal_alg_ne_zero hD₂.ne_zero
  have hsum : g + h = algebraMap k[X] (RatFunc k) (Q₁ + Q₂) +
      algebraMap k[X] (RatFunc k) (a₁ * D₂ + D₁ * a₂) / algebraMap k[X] (RatFunc k) (D₁ * D₂) := by
    conv_lhs => rw [h₁, h₂]
    rw [add_add_add_comm, div_add_div _ _ hD₁a hD₂a]
    simp only [map_add, map_mul]
  have hdeg : (a₁ * D₂ + D₁ * a₂).degree < (D₁ * D₂).degree := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact principal_degree_mul_lt hD₂.ne_zero r₁
    · rw [mul_comm D₁ a₂, mul_comm D₁ D₂]; exact principal_degree_mul_lt hD₁.ne_zero r₂
  rw [principal_resInfty_eq (g + h) _ _ _ (hD₁.mul hD₂) hdeg hsum, coeff_add,
    principal_coeff_mul_monic hD₁ hD₂ r₁, mul_comm D₁ a₂, mul_comm D₁ D₂,
    principal_coeff_mul_monic hD₂ hD₁ r₂]
  ring

theorem principal_resInfty_smul (c : k) (g : RatFunc k) : resInfty (c • g) = c * resInfty g := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_mul]; exact principal_resInfty_zero
  have h₀ := principal_eq_divByMonic_add g
  have hD := RatFunc.monic_denom g
  have hr := degree_modByMonic_lt g.num hD
  have hsm : c • g = algebraMap k[X] (RatFunc k) (Polynomial.C c * (g.num /ₘ g.denom)) +
      algebraMap k[X] (RatFunc k) (Polynomial.C c * (g.num %ₘ g.denom)) /
        algebraMap k[X] (RatFunc k) g.denom := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] (RatFunc k), algebraMap_eq]
    conv_lhs => rw [h₀]
    rw [mul_add, ← mul_div_assoc, ← map_mul, ← map_mul]
  rw [principal_resInfty_eq (c • g) _ _ _ hD (by rwa [degree_C_mul hc]) hsm, coeff_C_mul]
  show _ = c * -(_)
  ring

theorem principal_resInfty_neg (g : RatFunc k) : resInfty (-g) = -resInfty g := by
  have h := principal_resInfty_smul (-1) g
  rwa [neg_one_smul, neg_one_mul] at h

theorem principal_resInfty_sub (g h : RatFunc k) :
    resInfty (g - h) = resInfty g - resInfty h := by
  have e := principal_resInfty_add (g - h) h
  rw [sub_add_cancel] at e
  rw [e]; ring

theorem principal_res_eq_hyps {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) :
    ∃ (n : ℕ) (R S C : k[X]), ¬ p ∣ C ∧ R.degree < (p ^ n).degree ∧
      g = algebraMap k[X] (RatFunc k) R / algebraMap k[X] (RatFunc k) (p ^ n) +
        algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) C := by
  obtain ⟨S, hS⟩ := eq_principal_add_thm hp hirr g
  exact ⟨_, _, S, _, principal_not_dvd_cofactor hp hirr g, (principalNum_spec_thm hp hirr g).1, hS⟩

theorem principal_resInfty_eq_hyps (g : RatFunc k) :
    ∃ Q r B : k[X], B.Monic ∧ r.degree < B.degree ∧
      g = algebraMap k[X] (RatFunc k) Q +
        algebraMap k[X] (RatFunc k) r / algebraMap k[X] (RatFunc k) B :=
  ⟨_, _, _, RatFunc.monic_denom g, degree_modByMonic_lt _ (RatFunc.monic_denom g),
    principal_eq_divByMonic_add g⟩

end RatFun

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
