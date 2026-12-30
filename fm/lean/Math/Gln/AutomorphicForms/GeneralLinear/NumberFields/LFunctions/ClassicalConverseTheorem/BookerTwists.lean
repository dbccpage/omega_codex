import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.DilatedCoefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Classes

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.BookerConverse
open Classes Cusps
variable {κ : ArchimedeanType}

def eta (A : Datum κ) : ℂ := A.ε / sign κ A.e 1
lemma eta_ne (A : Datum κ) : eta A ≠ 0 := by
  rw [← norm_ne_zero_iff]; simp [eta, sign, A.norm]
lemma act_inj {f f' : ℍ → ℂ} {g : M2} (hg : g.det ≠ 0) (h : act κ f g = act κ f' g) : f = f' := by
  have u := Matrix.mul_nonsing_inv g hg.isUnit
  have v : g⁻¹.det ≠ 0 := by simpa using hg
  rw [← act_one κ f, ← act_one κ f', ← u, act_mul κ _ hg v, act_mul κ _ hg v, h]
variable {q : ℕ} [Fact q.Prime]
def B (ψ : DirichletCharacter ℂ q) (y : ZMod q) : ℂ := ψ y + if ψ = 1 ∧ y = 0 then 1 - (q : ℂ) else 0
lemma B_sum (ψ : DirichletCharacter ℂ q) : ∑ y, B ψ y = 0 := by
  simp only [B, Finset.sum_add_distrib]
  by_cases h : ψ = 1
  · simp [h, MulChar.sum_one_eq_card_units, Nat.totient_prime (Fact.out : q.Prime), (Fact.out : q.Prime).pos]
  · simp [h, MulChar.sum_eq_zero_of_ne_one h]
lemma B_mul (ψ : DirichletCharacter ℂ q) {a : ZMod q} (ha : a ≠ 0) (y : ZMod q) : B ψ (a * y) = ψ a * B ψ y := by
  by_cases h : ψ = 1 ∧ y = 0
  · simp [B, h, MulChar.one_apply ha.isUnit]
  · simp [B, h, ha]
lemma off_zero {u v : ZMod q → ℂ} (h : ∀ y ≠ 0, u y = v y) (e : ∑ y, u y = ∑ y, v y) (y : ZMod q) : u y = v y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      Finset.sum_congr rfl fun y hy => h y (Finset.ne_of_mem_erase hy)] at e
    exact add_right_cancel e
  · exact h y hy
lemma E_sum : ∑ y : ZMod q, conj (ZMod.stdAddChar y) = 0 := by
  rw [← map_sum, AddChar.sum_eq_zero_of_ne_one, map_zero]
  simpa using ZMod.isPrimitive_stdAddChar q one_ne_zero
lemma E_eq (n m : ℤ) : ex (n * ((m / q : ℚ) : ℝ)) = ZMod.stdAddChar (m * n : ZMod q) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, ex]; congr 1; push_cast; ring
lemma E_conj (y : ZMod q) : ZMod.stdAddChar y * conj (ZMod.stdAddChar y) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq]; simp

variable (h3 : St_four κ) (h1 : ForAllData St_series) (h2 : ForAllData St_cauchy)
include h3 h1 h2
lemma fricke (A : Datum κ) {M : ℕ} (hM : A.Q = M) : Expands κ (act κ A.f (om M)) (eta A • star A.c) := by
  have M0 : 0 < M := by exact_mod_cast hM ▸ A.pos
  convert ex_smul (eta A) (h3.1 _ _ (h1 κ A).1).2.2.1
  ext z
  have := h2 κ A z
  rw [hM] at this
  have n : (√(M : ℝ) * z : ℂ) ^ κ.k ≠ 0 := zpow_ne_zero _ (mul_ne_zero (sqrt_ne M0) z.ne_zero)
  rw [act_frickeMatrix_apply κ _ M0, ← ofReal_natCast, this, Pi.smul_apply, act_J, smul_eq_mul, eta, zpow_neg]
  field_simp
variable {D : Datum κ} {N : ℕ} (h : D.Level N) (hN : ¬q ∣ N)
include h hN
lemma twist (ψ : DirichletCharacter ℂ q) : ∃ g ν, ν ≠ 0 ∧ (ψ = 1 → ν = eta D * (D.β q).prod) ∧ Expands κ g (fun n => B ψ n * D.c n) ∧
    Expands κ (act κ g (om (N * q ^ 2))) fun n => ν * conj (B ψ n * D.c n) := by
  have hq : q.Prime := Fact.out
  have N0 := level_pos h
  by_cases hψ : ψ = 1; swap
  · obtain ⟨A, t, hQ, hβ⟩ := (h.2 q hq hN).2.2 ψ hψ
    have e : ∀ n : ℤ, B ψ n * D.c n = A.c n := fun n => by
      by_cases hn : (q : ℤ) ∣ n
      · obtain ⟨m, rfl⟩ := hn
        simp [B, hψ, c_rec A hq, hβ, e2, MulChar.map_zero]
      · simp [B, hψ, c_twist D t hn]
    exact ⟨A.f, eta A, eta_ne A, fun a => absurd a hψ, ex_congr (h1 κ A).1 e,
      ex_congr (fricke h3 h1 h2 A (by rw [hQ]; push_cast; rfl)) fun n => by simp [e]⟩
  have dil : ∀ {f c}, Expands κ f c → Expands κ (act κ f (dg q 1)) (dl q c) := fun a => ((h3.1 _ _ a).2.2.2 q hq.pos).1
  have q0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have N1 : (0 : ℚ) < N := by exact_mod_cast N0
  have sw : ∀ f (M : ℕ), 0 < M → act κ (act κ f (dg q 1)) (om (M * q)) = act κ f (om M) ∧ act κ f (om (M * q)) = act κ (act κ f (om M)) (dg q 1) := fun f M M0 => by
    have : (0 : ℚ) < M := by exact_mod_cast M0
    constructor
    · rw [← act_scalar κ (act κ f (om M)) q0, ← act_mul κ _ (by simp [q0.ne']) (by simp [q0.ne', this.ne']),
        ← act_mul κ _ (by simp [this.ne']) (by simp [q0.ne'])]
      congr 1; simp [dg, om]
    · rw [← act_mul κ _ (by simp [this.ne']) (by simp [q0.ne'])]
      congr 1; simp [dg, om]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (h.2 q hq hN).1
  have ha : a * conj a = 1 := by rw [mul_conj, normSq_eq_norm_sq, (h.2 q hq hN).2.1 a (by simp [hab])]; simp
  have hb : b * conj b = 1 := by rw [mul_conj, normSq_eq_norm_sq, (h.2 q hq hN).2.1 b (by simp [hab])]; simp
  have e : ∀ n : ℤ, B ψ n * D.c n = D.c n + -(√(q : ℝ) * (a + b)) * dl q D.c n + a * b * dl q (dl q D.c) n := fun n => by
    by_cases hn : (q : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hn
      have d : ∀ c, dl q c (q * m) = c m := fun c => by simp [dl, hq.ne_zero]
      have s := sqrt_sq' q
      have s0 := sqrt_ne hq.pos
      simp only [d, c_rec D hq, hab]
      simp [B, hψ, e2, MulChar.map_zero]
      generalize ((√(q : ℝ) : ℝ) : ℂ) = r at *
      rw [s]; field_simp; ring
    · have : (n : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [B, hψ, dl, hn, this, MulChar.one_apply this.isUnit]
  have f0 := (h1 κ D).1
  have f1 := fricke h3 h1 h2 D h.1
  have d0 : 0 < (om (N * q * q)).det := by simp; positivity
  refine ⟨_, _, mul_ne_zero (eta_ne D) (prod_ne h hq hN), fun _ => rfl,
    ex_congr (ex_add (ex_add f0 (ex_smul (-(√(q : ℝ) * (a + b))) (dil f0))) (ex_smul (a * b) (dil (dil f0)))) e, ?_⟩
  rw [sq, ← mul_assoc, act_add, act_add, act_smul κ _ _ d0, act_smul κ _ _ d0, (sw _ _ (Nat.mul_pos N0 hq.pos)).1, (sw _ _ (Nat.mul_pos N0 hq.pos)).1,
    (sw _ _ N0).1, (sw _ _ (Nat.mul_pos N0 hq.pos)).2, (sw _ _ N0).2]
  refine ex_congr (ex_add (ex_add (dil (dil f1)) (ex_smul _ (dil f1))) (ex_smul _ f1)) fun n => ?_
  have ds : ∀ c : ℤ → ℂ, dl q (eta D • star c) = eta D • star (dl q c) := fun c => by
    ext n; simp only [dl, Pi.smul_apply, Pi.star_apply]; split_ifs <;> simp
  simp only [e, ds, hab]
  simp
  linear_combination eta D * (-√(q : ℝ) * conj (dl q D.c n) * (b * ha + a * hb) + conj (dl q (dl q D.c) n) * (b * conj b * ha + hb))
lemma row : ∃ S : ZMod q → ℂ, (∀ s, (∀ y ≠ 0, S y = s) → ∀ y, S y = (D.β q).prod⁻¹) ∧
    ∀ γ ∈ Gamma0 N, γ 0 0 = q → Expands κ (D.f ∣[κ.k] γ) fun n => S (γ 0 1 * n) * D.c n := by
  have hq : q.Prime := Fact.out
  have N0 := level_pos h
  have N1 : (N : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  choose g ν a1 a2 a3 a4 using twist h3 h1 h2 h hN
  obtain ⟨t, ht⟩ := exists_chars fun y : ZMod q => conj (ZMod.stdAddChar y)
  have sm : ∀ u : DirichletCharacter ℂ q → ℂ, ∑ y, ∑ ψ, u ψ * B ψ y = 0 := fun u => by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, B_sum]
  have hE : ∀ y, conj (ZMod.stdAddChar y) = ∑ ψ, t ψ * B ψ y := off_zero (fun y hy => by simp [ht y hy.isUnit, B, hy]) (by rw [E_sum, sm])
  refine ⟨fun y => ZMod.stdAddChar y * ∑ ψ, eta D * conj (t ψ) * ψ N / ν ψ * B ψ y, fun s hs => ?_, fun γ hγ e => ?_⟩
  · have := off_zero (u := fun y => ∑ ψ, eta D * conj (t ψ) * ψ N / ν ψ * B ψ y) (v := fun y => s * conj (ZMod.stdAddChar y))
      (fun y hy => by simp only [← hs y hy]; rw [mul_right_comm, E_conj, one_mul]) (by rw [sm, ← Finset.mul_sum, E_sum, mul_zero])
    have z := this 0
    have z' := congrArg conj (hE 0)
    simp [B, a2 1 rfl, MulChar.one_apply N1.isUnit, MulChar.map_zero] at z z'
    intro y
    have e0 := eta_ne D
    have e1 := prod_ne h hq hN
    show _ * _ = _
    rw [this, mul_left_comm _ s, E_conj, ← z]
    field_simp
    exact z'.symm
  obtain ⟨m, hm⟩ : (N : ℤ) ∣ -γ 1 0 := by rwa [dvd_neg, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Gamma0_mem]
  have dt : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.det_coe
  have dt' : q * γ 1 1 + γ 0 1 * N * m = 1 := by rw [← e]; linear_combination dt - γ 0 1 * hm
  have dq : (γ 0 1 * N * m : ZMod q) = 1 := by simpa using congrArg (Int.cast (R := ZMod q)) dt'
  have m0 : (m : ZMod q) ≠ 0 := fun z => by simp [z] at dq
  have b0 : (γ 0 1 : ZMod q) ≠ 0 := fun z => by simp [z] at dq
  have cj : ∀ ψ : DirichletCharacter ℂ q, conj (ψ m) = ψ (γ 0 1) * ψ N := fun ψ => by
    rw [← inv_eq_conj (show ‖ψ m‖ = 1 from ψ.unit_norm_eq_one m0.isUnit.unit)]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul]; exact (congrArg ψ dq).trans ψ.map_one)).symm
  have q0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have d0 : 0 < (om (N * q ^ 2)).det := by simp; positivity
  have mat : zq γ * up (-(γ 0 1 / q)) * om (N * q ^ 2) = om N * up (m / q) * dg q q := by
    have u : (q : ℚ) * γ 1 1 + γ 0 1 * N * m = 1 := by exact_mod_cast dt'
    have v : (γ 1 0 : ℚ) = -(N * m) := by exact_mod_cast neg_eq_iff_eq_neg.1 hm
    rw [ratCastSL_eq, e, v]
    ext i j; fin_cases i <;> fin_cases j <;> simp [up, om, dg] <;> field_simp
    · simp
    · linear_combination u
  have key : act κ (D.f ∣[κ.k] γ) (up (-(γ 0 1 / q))) = ∑ ψ, (eta D * conj (t ψ * ψ m) / ν ψ) • g ψ := by
    refine act_inj (κ := κ) d0.ne' (ex_uniq (κ := κ) (c := fun n => eta D * ZMod.stdAddChar (m * n : ZMod q) * conj (D.c n)) ?_ ?_)
    · rw [← act_ratCastSL_eq_slash, ← act_mul κ D.f (by simp) (by simp), ← act_mul κ _ (by simp) d0.ne', mat, act_mul κ _ (by simp [N0.ne']) (by simp [q0.ne']),
        act_scalar κ _ q0, act_mul κ _ (by simp [N0.ne']) (by simp)]
      refine ex_congr ((h3.1 _ _ (fricke h3 h1 h2 D h.1)).2.1 _) fun n => ?_
      simp only [E_eq, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_def]; ring
    · simp only [act_sum, act_smul κ _ _ d0]
      refine ex_congr (ex_sum _ fun ψ _ => ex_smul _ (a4 ψ)) fun n => ?_
      rw [← conj_conj (ZMod.stdAddChar _), hE, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have := a1 ψ
      simp only [B_mul ψ m0, map_mul, Pi.smul_apply, smul_eq_mul]; field_simp
  have := (h3.1 _ _ (key ▸ ex_sum _ fun ψ _ => ex_smul (eta D * conj (t ψ * ψ m) / ν ψ) (a3 ψ))).2.1 (γ 0 1 / q)
  rw [← act_mul κ _ (by simp) (by simp), show up (-(γ 0 1 / q)) * up (γ 0 1 / q) = 1 by simp [up, ← Matrix.one_fin_two], act_one] at this
  refine ex_congr this fun n => ?_
  rw [E_eq, mul_assoc, Finset.sum_mul, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => ?_
  simp only [B_mul ψ b0, map_mul, cj, Pi.smul_apply, smul_eq_mul]; ring

end GeneralLinearForms.ClassicalNewforms.BookerConverse
