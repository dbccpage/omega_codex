import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorMultisetLemmas

theorem tens_add_l (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by
  simp [tens, Multiset.add_bind]
theorem tens_add_r (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.map_add, Multiset.bind_add]
theorem tens_sc_l (c : ℂ) (s t : Multiset ℂ) : tens (sc c s) t = sc c (tens s t) := by
  simp [tens, sc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, mul_assoc]
theorem tens_sc_r (c : ℂ) (s t : Multiset ℂ) : tens s (sc c t) = sc c (tens s t) := by
  simp only [tens, sc, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 1; funext a; congr 1; funext b; ring
theorem sc_sc (c d : ℂ) (t : Multiset ℂ) : sc c (sc d t) = sc (c * d) t := by
  simp [sc, Multiset.map_map, mul_assoc]
theorem sc_one (t : Multiset ℂ) : sc 1 t = t := by simp [sc]
theorem sc_add (c : ℂ) (s t : Multiset ℂ) : sc c (s + t) = sc c s + sc c t := by simp [sc, Multiset.map_add]
theorem conjMultiset_add₃ (s t : Multiset ℂ) : cj (s + t) = cj s + cj t := by simp [cj, Multiset.map_add]
theorem conjMultiset_scale_ofReal (c : ℝ) (t : Multiset ℂ) : cj (sc (c : ℂ) t) = sc (c : ℂ) (cj t) := by
  simp [cj, sc, Multiset.map_map]
theorem y_expand {a : ℝ} (ha : a ≠ 0) (U : Multiset ℂ) :
    tens (sc (a : ℂ) U + sc ((a⁻¹ : ℝ) : ℂ) U) (cj (sc (a : ℂ) U + sc ((a⁻¹ : ℝ) : ℂ) U)) =
      sc ((a ^ 2 : ℝ) : ℂ) (tens U (cj U)) + tens U (cj U) + tens U (cj U) + sc (((a⁻¹) ^ 2 : ℝ) : ℂ) (tens U (cj U)) := by
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp only [conjMultiset_add₃, conjMultiset_scale_ofReal, tens_add_l, tens_add_r, tens_sc_l, tens_sc_r, sc_add, sc_sc]
  have h1 : (a : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
  have h2 : ((a⁻¹ : ℝ) : ℂ) * (a : ℂ) = 1 := by push_cast; field_simp
  rw [h1, h2, sc_one]
  push_cast
  rw [sq, sq]
  abel_nf
theorem un_tens_cj_of_un {U : Multiset ℂ} (h : IsUnitaryMultiset U) : IsUnitaryMultiset (tens U (cj U)) := by
  intro z hz
  simp only [tens, cj, Multiset.mem_bind, Multiset.mem_map] at hz
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hz
  simp [h a ha, h b hb]
theorem card_tens (s t : Multiset ℂ) : (tens s t).card = s.card * t.card := by
  simp [tens, Multiset.card_bind]
theorem card_sc (c : ℂ) (t : Multiset ℂ) : (sc c t).card = t.card := by simp [sc]
theorem card_conjMultiset₂ (t : Multiset ℂ) : (cj t).card = t.card := by simp [cj]
theorem lev_add (s t : Multiset ℂ) (r : ℝ) : lev (s + t) r = lev s r + lev t r := by
  simp [lev, Multiset.filter_add, Multiset.map_add]
theorem lev_zero (r : ℝ) : lev 0 r = 0 := by simp [lev]
theorem lev_bind {β : Type} (M : Multiset β) (f : β → Multiset ℂ) (r : ℝ) :
    lev (M.bind f) r = M.bind fun b => lev (f b) r := by
  induction M using Multiset.induction_on with
  | empty => simp [lev_zero]
  | cons b M ih => simp [lev_add, ih]
theorem lev_sc {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (T : Multiset ℂ) :
    lev (sc (c : ℂ) T) (c * r) = lev T r := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [lev, sc, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  have : (T.filter fun a => ‖(c : ℂ) * a‖ = c * r) = T.filter fun a => ‖a‖ = r := by
    apply Multiset.filter_congr
    intro a _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact ⟨fun h => mul_left_cancel₀ hc.ne' h, fun h => by rw [h]⟩
  rw [this]
  apply Multiset.map_congr rfl
  intro a _
  push_cast
  field_simp
theorem lev_eq_zero {T : Multiset ℂ} {r : ℝ} (h : ∀ a ∈ T, ‖a‖ ≠ r) : lev T r = 0 := by
  have : T.filter (fun a => ‖a‖ = r) = 0 := Multiset.filter_eq_nil.2 h
  simp [lev, this]
theorem level_one_of_unimodular {U : Multiset ℂ} (h : IsUnitaryMultiset U) : lev U 1 = U := by
  have : U.filter (fun a => ‖a‖ = 1) = U := Multiset.filter_eq_self.2 h
  simp [lev, this]
theorem unimodular_level {T : Multiset ℂ} {r : ℝ} (hr : 0 < r) : IsUnitaryMultiset (lev T r) := by
  intro z hz
  simp only [lev, Multiset.mem_map, Multiset.mem_filter] at hz
  obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hz
  rw [norm_div, ha, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
theorem sc_lev {T : Multiset ℂ} {r : ℝ} (hr : 0 < r) : sc (r : ℂ) (lev T r) = T.filter fun a => ‖a‖ = r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [lev, sc, Multiset.map_map, Function.comp_def]
  conv_rhs => rw [← Multiset.map_id (T.filter fun a => ‖a‖ = r)]
  apply Multiset.map_congr rfl
  intro a _
  simp only [id]
  field_simp
theorem mem_lev {T : Multiset ℂ} {r : ℝ} {z : ℂ} (hz : z ∈ lev T r) : ∃ a ∈ T, ‖a‖ = r := by
  simp only [lev, Multiset.mem_map, Multiset.mem_filter] at hz
  obtain ⟨a, ⟨h1, h2⟩, _⟩ := hz
  exact ⟨a, h1, h2⟩
def IsConjInvClosed (T : Multiset ℂ) : Prop := cj T = T.map (·⁻¹)
theorem map_conj_inv_of_isConjInvClosed {T : Multiset ℂ} (h : IsConjInvClosed T) : T.map (fun z => (conj z)⁻¹) = T := by
  have : (cj T).map (·⁻¹) = (T.map (·⁻¹)).map (·⁻¹) := by rw [show cj T = _ from h]
  simpa [cj, Multiset.map_map, Function.comp_def] using this
theorem lev_inv {T : Multiset ℂ} (h : IsConjInvClosed T) {a : ℝ} (ha : 0 < a) : lev T a⁻¹ = lev T a := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  conv_lhs => rw [← map_conj_inv_of_isConjInvClosed h]
  simp only [lev, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  have : (T.filter fun z => ‖(conj z)⁻¹‖ = a⁻¹) = T.filter fun z => ‖z‖ = a := by
    apply Multiset.filter_congr
    intro z _
    rw [norm_inv, Complex.norm_conj, inv_inj]
  rw [this]
  apply Multiset.map_congr rfl
  intro z hz
  have hz' := (Multiset.mem_filter.1 hz).2
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz'; exact ha.ne hz'
  have hcz : conj z ≠ 0 := by simpa using hz0
  have hzz : z * conj z = (a : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz']; push_cast; ring
  push_cast
  field_simp
  linear_combination -hzz
theorem two_level {T : Multiset ℂ} (h : IsConjInvClosed T) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ a⁻¹)
    (hn : ∀ z ∈ T, ‖z‖ = a ∨ ‖z‖ = a⁻¹) : T = sc (a : ℂ) (lev T a) + sc ((a⁻¹ : ℝ) : ℂ) (lev T a) := by
  have h1 := Multiset.filter_add_not (fun z => ‖z‖ = a) T
  have h2 : (T.filter fun z => ¬ ‖z‖ = a) = T.filter fun z => ‖z‖ = a⁻¹ := by
    apply Multiset.filter_congr
    intro z hz
    rcases hn z hz with h3 | h3
    · rw [h3]; exact ⟨fun h4 => absurd rfl h4, fun h4 => absurd h4 ha1⟩
    · rw [h3]; exact ⟨fun _ => rfl, fun _ => ha1.symm⟩
  have h3 : sc ((a⁻¹ : ℝ) : ℂ) (lev T a) = T.filter fun z => ‖z‖ = a⁻¹ := by
    rw [← lev_inv h ha]; exact sc_lev (inv_pos.2 ha)
  rw [h3, sc_lev ha, ← h2, h1]
theorem card_two {T : Multiset ℂ} (h : IsConjInvClosed T) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ a⁻¹)
    (hn : ∀ z ∈ T, ‖z‖ = a ∨ ‖z‖ = a⁻¹) : T.card = 2 * (lev T a).card := by
  conv_lhs => rw [two_level h ha ha1 hn]
  simp only [Multiset.card_add, card_sc]; ring
theorem card_lev_inv {T : Multiset ℂ} (h : IsConjInvClosed T) {a : ℝ} (ha : 0 < a) : (lev T a⁻¹).card = (lev T a).card := by
  rw [lev_inv h ha]
theorem powerSum_add₇ (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by
  simp [pw, Multiset.map_add]
theorem powerSum_scale₄ (c : ℂ) (t : Multiset ℂ) (m : ℕ) : pw (sc c t) m = c ^ m * pw t m := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, sc]
  | cons a t ih =>
    simp only [pw, sc, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, mul_pow]; ring
theorem norm_powerSum_le_card₄ {T : Multiset ℂ} (m : ℕ) (h : ∀ a ∈ T, ‖a‖ ≤ 1) : ‖pw T m‖ ≤ T.card := by
  induction T using Multiset.induction_on with
  | empty => simp [pw]
  | cons a t ih =>
    have h1 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have h2 : ‖a ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h a (Multiset.mem_cons_self a t))
    simp only [pw, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h1 ⊢
    push_cast
    have := norm_add_le (a ^ m) (t.map (· ^ m)).sum
    linarith
theorem norm_pw_lev_sq_le_of_norm_le_one {T : Multiset ℂ} {R : ℝ} (hR : 0 < R) (j : ℕ) (hn : ∀ a ∈ T, ‖a‖ = R ∨ ‖a‖ ≤ 1) :
    (R ^ j) ^ 2 * ‖pw (lev T R) j‖ ^ 2 ≤ 2 * ‖pw T j‖ ^ 2 + 2 * (T.card : ℝ) ^ 2 := by
  have h1 := Multiset.filter_add_not (fun z => ‖z‖ = R) T
  rw [← sc_lev hR] at h1
  have h2 : pw T j = (R : ℂ) ^ j * pw (lev T R) j + pw (T.filter fun z => ¬ ‖z‖ = R) j := by
    conv_lhs => rw [← h1]
    rw [powerSum_add₇, powerSum_scale₄]
  have h3 : ‖pw (T.filter fun z => ¬ ‖z‖ = R) j‖ ≤ T.card := by
    refine (norm_powerSum_le_card₄ j ?_).trans ?_
    · intro a ha
      have := Multiset.mem_filter.1 ha
      rcases hn a this.1 with h4 | h4
      · exact absurd h4 this.2
      · exact h4
    · exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
  have h4 : R ^ j * ‖pw (lev T R) j‖ ≤ ‖pw T j‖ + T.card := by
    have h5 : (R : ℂ) ^ j * pw (lev T R) j = pw T j - pw (T.filter fun z => ¬ ‖z‖ = R) j := by rw [h2]; ring
    have h6 : ‖(R : ℂ) ^ j * pw (lev T R) j‖ = R ^ j * ‖pw (lev T R) j‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [← h6, h5]
    exact (norm_sub_le _ _).trans (by linarith)
  have h7 : 0 ≤ R ^ j * ‖pw (lev T R) j‖ := by positivity
  have h8 : (0 : ℝ) ≤ ‖pw T j‖ := norm_nonneg _
  have h9 : (0 : ℝ) ≤ T.card := by positivity
  nlinarith [sq_nonneg (‖pw T j‖ - (T.card : ℝ)), mul_self_le_mul_self h7 h4]
theorem multisetDefect_nonneg (V : Multiset ℂ) : 0 ≤ dd V := by unfold dd; positivity
theorem dd_add_le_two_mul_add (s t : Multiset ℂ) : dd (s + t) ≤ 2 * dd s + 2 * dd t := by
  have key : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h1 := norm_add_le x y
    have h2 : 0 ≤ ‖x + y‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, mul_self_le_mul_self h2 h1]
  simp only [dd, powerSum_add₇]
  linarith [key (pw s 1) (pw t 1), key (pw s 2) (pw t 2)]
theorem bind_split {β : Type} (M : Multiset β) (P P' : β → Prop) [DecidablePred P] [DecidablePred P']
    (g : β → Multiset ℂ) (hd : ∀ b ∈ M, ¬ (P b ∧ P' b)) (h0 : ∀ b ∈ M, ¬ P b → ¬ P' b → g b = 0) :
    M.bind g = (M.filter P).bind g + (M.filter P').bind g := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    have ih' := ih (fun c hc => hd c (Multiset.mem_cons_of_mem hc)) (fun c hc => h0 c (Multiset.mem_cons_of_mem hc))
    have hb := hd b (Multiset.mem_cons_self b M)
    by_cases h1 : P b
    · have h2 : ¬ P' b := fun h => hb ⟨h1, h⟩
      rw [Multiset.filter_cons_of_pos _ h1, Multiset.filter_cons_of_neg _ h2]
      simp only [Multiset.cons_bind, ih', add_assoc]
    · by_cases h2 : P' b
      · rw [Multiset.filter_cons_of_neg _ h1, Multiset.filter_cons_of_pos _ h2]
        simp only [Multiset.cons_bind, ih']
        abel
      · rw [Multiset.filter_cons_of_neg _ h1, Multiset.filter_cons_of_neg _ h2]
        simp only [Multiset.cons_bind, ih', h0 b (Multiset.mem_cons_self b M) h1 h2, zero_add]
end TensorMultisetLemmas
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorMultisetLemmas

variable {C : Type}
def bY (S : C → Multiset ℂ) (Q : ℝ) (Y : Multiset (C × ℝ)) : Multiset ℂ :=
  Y.bind fun p => sc ((Q ^ p.2 : ℝ) : ℂ) (S p.1)
def tt (Q e : ℝ) (U : Multiset ℂ) : Multiset ℂ := sc ((Q ^ e : ℝ) : ℂ) U + sc ((Q ^ (-e) : ℝ) : ℂ) U
theorem eq_of_rpow_eq_rpow {Q x y : ℝ} (hQ : 1 < Q) (h : Q ^ x = Q ^ y) : x = y :=
  (Real.strictMono_rpow_of_base_gt_one hQ).injective h
theorem tt_neg (Q e : ℝ) (U : Multiset ℂ) : tt Q (-e) U = tt Q e U := by
  simp only [tt, neg_neg]; rw [add_comm]
theorem y_form {Q : ℝ} (e : ℝ) (hQ : 1 < Q) (U : Multiset ℂ) :
    tens (tt Q e U) (cj (tt Q e U)) = sc ((Q ^ (2 * e) : ℝ) : ℂ) (tens U (cj U)) + tens U (cj U) + tens U (cj U) +
      sc ((Q ^ (-(2 * e)) : ℝ) : ℂ) (tens U (cj U)) := by
  have hQ0 : 0 < Q := by linarith
  have h1 : Q ^ (-e) = (Q ^ e)⁻¹ := Real.rpow_neg hQ0.le e
  have h2 : (Q ^ e) ^ 2 = Q ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; push_cast; ring
  have h3 : ((Q ^ e)⁻¹) ^ 2 = Q ^ (-(2 * e)) := by rw [inv_pow, h2, Real.rpow_neg hQ0.le]
  rw [tt, h1, y_expand (Real.rpow_pos_of_pos hQ0 e).ne', h2, h3]
theorem norm_eq_of_mem_scale_unimodular {c : ℝ} (hc : 0 < c) {W : Multiset ℂ} (hW : IsUnitaryMultiset W) {z : ℂ} (hz : z ∈ sc (c : ℂ) W) : ‖z‖ = c := by
  simp only [sc, Multiset.mem_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [norm_mul, hW u hu, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_one]
theorem y_norm {Q : ℝ} (e : ℝ) (hQ : 1 < Q) {U : Multiset ℂ} (hU : IsUnitaryMultiset U) {z : ℂ}
    (hz : z ∈ tens (tt Q e U) (cj (tt Q e U))) : ‖z‖ = Q ^ (2 * e) ∨ ‖z‖ = 1 ∨ ‖z‖ = Q ^ (-(2 * e)) := by
  have hQ0 : 0 < Q := by linarith
  rw [y_form e hQ, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add] at hz
  rcases hz with ((h | h) | h) | h
  · exact Or.inl (norm_eq_of_mem_scale_unimodular (Real.rpow_pos_of_pos hQ0 _) (un_tens_cj_of_un hU) h)
  · exact Or.inr (Or.inl (un_tens_cj_of_un hU z h))
  · exact Or.inr (Or.inl (un_tens_cj_of_un hU z h))
  · exact Or.inr (Or.inr (norm_eq_of_mem_scale_unimodular (Real.rpow_pos_of_pos hQ0 _) (un_tens_cj_of_un hU) h))
theorem lev_y {Q e : ℝ} (hQ : 1 < Q) (he : e ≠ 0) {U : Multiset ℂ} (hU : IsUnitaryMultiset U) :
    lev (tens (tt Q e U) (cj (tt Q e U))) (Q ^ (2 * e)) = tens U (cj U) := by
  have hQ0 : 0 < Q := by linarith
  have hR : 0 < Q ^ (2 * e) := Real.rpow_pos_of_pos hQ0 _
  have hW := un_tens_cj_of_un hU
  have h1 : (1 : ℝ) ≠ Q ^ (2 * e) := by
    intro h
    have : Q ^ (0 : ℝ) = Q ^ (2 * e) := by rw [Real.rpow_zero]; exact h
    have := eq_of_rpow_eq_rpow hQ this
    apply he; linarith
  have h2 : lev (tens U (cj U)) (Q ^ (2 * e)) = 0 :=
    lev_eq_zero fun a ha => by rw [hW a ha]; exact h1
  have h3 : lev (sc ((Q ^ (-(2 * e)) : ℝ) : ℂ) (tens U (cj U))) (Q ^ (2 * e)) = 0 := by
    refine lev_eq_zero fun a ha => ?_
    rw [norm_eq_of_mem_scale_unimodular (Real.rpow_pos_of_pos hQ0 _) hW ha]
    intro h
    have := eq_of_rpow_eq_rpow hQ h
    apply he; linarith
  have h4 : lev (sc ((Q ^ (2 * e) : ℝ) : ℂ) (tens U (cj U))) (Q ^ (2 * e)) = tens U (cj U) := by
    have := lev_sc hR one_pos (tens U (cj U))
    rw [mul_one, level_one_of_unimodular hW] at this
    exact this
  rw [y_form e hQ, lev_add, lev_add, lev_add, h2, h3, h4]
  simp
theorem lin {x u e : ℝ} (he : 0 < e) (hx : |x| ≤ e) (h1 : x + u = 2 * e ∨ x + u = 0 ∨ x + u = -(2 * e))
    (h2 : x - u = 2 * e ∨ x - u = 0 ∨ x - u = -(2 * e)) :
    (x = e ∧ (u = e ∨ u = -e)) ∨ (x = -e ∧ (u = e ∨ u = -e)) ∨ (x = 0 ∧ (u = 2 * e ∨ u = 0 ∨ u = -(2 * e))) := by
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  rcases h1 with h | h | h <;> rcases h2 with g | g | g
  · exfalso; linarith
  · exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr (Or.inr ⟨by linarith, Or.inl (by linarith)⟩)
  · exact Or.inl ⟨by linarith, Or.inr (by linarith)⟩
  · exact Or.inr (Or.inr ⟨by linarith, Or.inr (Or.inl (by linarith))⟩)
  · exact Or.inr (Or.inl ⟨by linarith, Or.inl (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨by linarith, Or.inr (Or.inr (by linarith))⟩)
  · exact Or.inr (Or.inl ⟨by linarith, Or.inr (by linarith)⟩)
  · exfalso; linarith
theorem conj_inv_mem_of_isConjInvClosed {T : Multiset ℂ} (h : IsConjInvClosed T) {a : ℂ} (ha : a ∈ T) : (conj a)⁻¹ ∈ T := by
  rw [← map_conj_inv_of_isConjInvClosed h]; exact Multiset.mem_map_of_mem _ ha
theorem lvl {Q x u e b : ℝ} (hQ : 1 < Q) (hb : b = Q ^ u)
    (h : Q ^ x * b = Q ^ (2 * e) ∨ Q ^ x * b = 1 ∨ Q ^ x * b = Q ^ (-(2 * e))) :
    x + u = 2 * e ∨ x + u = 0 ∨ x + u = -(2 * e) := by
  have hQ0 : 0 < Q := by linarith
  rw [hb, ← Real.rpow_add hQ0] at h
  rcases h with h | h | h
  · exact Or.inl (eq_of_rpow_eq_rpow hQ h)
  · refine Or.inr (Or.inl (eq_of_rpow_eq_rpow hQ ?_)); rw [h, Real.rpow_zero]
  · exact Or.inr (Or.inr (eq_of_rpow_eq_rpow hQ h))
theorem classify {Q e x : ℝ} (hQ : 1 < Q) (he : 0 < e) (hx : |x| ≤ e) {T : Multiset ℂ} (hc : IsConjInvClosed T)
    (h0 : ∀ a ∈ T, a ≠ 0)
    (hy : ∀ a ∈ T, Q ^ x * ‖a‖ = Q ^ (2 * e) ∨ Q ^ x * ‖a‖ = 1 ∨ Q ^ x * ‖a‖ = Q ^ (-(2 * e))) (a : ℂ) (ha : a ∈ T) :
    (x = e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨ (x = -e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨
      (x = 0 ∧ (‖a‖ = Q ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = Q ^ (-(2 * e)))) := by
  have hQ0 : 0 < Q := by linarith
  have hn : 0 < ‖a‖ := norm_pos_iff.2 (h0 a ha)
  obtain ⟨u, hu⟩ : ∃ u, ‖a‖ = Q ^ u := ⟨Real.logb Q ‖a‖, (Real.rpow_logb hQ0 hQ.ne' hn).symm⟩
  have h1 := lvl hQ hu (hy a ha)
  have hu' : ‖(conj a)⁻¹‖ = Q ^ (-u) := by
    rw [norm_inv, Complex.norm_conj, hu, Real.rpow_neg hQ0.le]
  have h2 := lvl hQ hu' (hy _ (conj_inv_mem_of_isConjInvClosed hc ha))
  rw [← sub_eq_add_neg] at h2
  rcases lin he hx h1 h2 with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩
  · exact Or.inl ⟨h, g.imp (fun g => by rw [hu, g]) (fun g => by rw [hu, g])⟩
  · exact Or.inr (Or.inl ⟨h, g.imp (fun g => by rw [hu, g]) (fun g => by rw [hu, g])⟩)
  · refine Or.inr (Or.inr ⟨h, g.imp (fun g => by rw [hu, g]) (fun g => g.imp (fun g => by rw [hu, g, Real.rpow_zero]) (fun g => by rw [hu, g]))⟩)
theorem lev_sc' {Q : ℝ} (hQ : 0 < Q) (x z : ℝ) (T : Multiset ℂ) :
    lev (sc ((Q ^ x : ℝ) : ℂ) T) (Q ^ z) = lev T (Q ^ (z - x)) := by
  have : Q ^ z = Q ^ x * Q ^ (z - x) := by rw [← Real.rpow_add hQ]; congr 1; ring
  rw [this, lev_sc (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hQ _)]
theorem top_level_eq_bind_add_bind {S : C → Multiset ℂ} {Q e : ℝ} {Y : Multiset (C × ℝ)} (hQ : 1 < Q) (he : e ≠ 0)
    (hs : ∀ p ∈ Y, p.2 = e ∨ p.2 = -e ∨ p.2 = 0)
    (hn : ∀ p ∈ Y, p.2 ≠ 0 → ∀ a ∈ S p.1, ‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e)) :
    lev (bY S Q Y) (Q ^ (2 * e)) = (Y.filter fun p => p.2 = e).bind (fun p => lev (S p.1) (Q ^ e)) +
      (Y.filter fun p => p.2 = 0).bind (fun p => lev (S p.1) (Q ^ (2 * e))) := by
  have hQ0 : 0 < Q := by linarith
  rw [bY, lev_bind, bind_split Y (fun p => p.2 = e) (fun p => p.2 = 0)]
  · congr 1
    · apply Multiset.bind_congr
      intro p hp
      rw [(Multiset.mem_filter.1 hp).2, lev_sc' hQ0]
      congr 2; ring
    · apply Multiset.bind_congr
      intro p hp
      rw [(Multiset.mem_filter.1 hp).2, Real.rpow_zero, Complex.ofReal_one, sc_one]
  · rintro p _ ⟨h1, h2⟩
    exact he (h1.symm.trans h2)
  · intro p hp h1 h2
    have h3 : p.2 = -e := by
      rcases hs p hp with h | h | h
      · exact absurd h h1
      · exact h
      · exact absurd h h2
    rw [h3, lev_sc' hQ0]
    refine lev_eq_zero fun a ha h => ?_
    rcases hn p hp h2 a ha with g | g
    · have := eq_of_rpow_eq_rpow hQ (g.symm.trans h); apply he; linarith
    · have := eq_of_rpow_eq_rpow hQ (g.symm.trans h); apply he; linarith
end TensorMultisetLemmas
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorMultisetLemmas

variable {C : Type}
structure Pt (S : C → Multiset ℂ) (rk : C → ℕ) (Q e : ℝ) (Y : Multiset (C × ℝ)) (U : Multiset ℂ) : Prop where
  hQ : 1 < Q
  he : 0 < e
  hx : ∀ p ∈ Y, |p.2| ≤ e
  clo : ∀ p ∈ Y, IsConjInvClosed (S p.1)
  ne : ∀ p ∈ Y, ∀ a ∈ S p.1, a ≠ 0
  card : ∀ p ∈ Y, (S p.1).card = rk p.1
  pos : ∀ p ∈ Y, 0 < rk p.1
  eq : bY S Q Y = tens (tt Q e U) (cj (tt Q e U))
  U3 : U.card = 3
  Uu : IsUnitaryMultiset U
def HalfRankSum (rk : C → ℕ) (Y : Multiset (C × ℝ)) (e : ℝ) : ℕ := ((Y.filter fun p => p.2 = e).map fun p => rk p.1 / 2).sum
def LevelMultiset (S : C → Multiset ℂ) (Q : ℝ) (Y : Multiset (C × ℝ)) (e : ℝ) : Multiset ℂ :=
  (Y.filter fun p => p.2 = 0).bind fun p => lev (S p.1) (Q ^ (2 * e))
variable {S : C → Multiset ℂ} {rk : C → ℕ} {Q e : ℝ} {Y : Multiset (C × ℝ)} {U : Multiset ℂ}
namespace Pt
theorem Q0 (h : Pt S rk Q e Y U) : 0 < Q := by linarith [h.hQ]
theorem cl (h : Pt S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (a : ℂ) (ha : a ∈ S p.1) :
    (p.2 = e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨ (p.2 = -e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨
      (p.2 = 0 ∧ (‖a‖ = Q ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = Q ^ (-(2 * e)))) := by
  refine classify h.hQ h.he (h.hx p hp) (h.clo p hp) (h.ne p hp) ?_ a ha
  intro b hb
  have h1 : ((Q ^ p.2 : ℝ) : ℂ) * b ∈ bY S Q Y :=
    Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map_of_mem _ hb⟩
  rw [h.eq] at h1
  have h2 := y_norm e h.hQ h.Uu h1
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h.Q0 _).le] at h2
theorem ex (h : Pt S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) : ∃ a, a ∈ S p.1 := by
  apply Multiset.card_pos_iff_exists_mem.1
  rw [h.card p hp]; exact h.pos p hp
theorem shift (h : Pt S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) : p.2 = e ∨ p.2 = -e ∨ p.2 = 0 := by
  obtain ⟨a, ha⟩ := h.ex hp
  rcases h.cl hp a ha with g | g | g
  · exact Or.inl g.1
  · exact Or.inr (Or.inl g.1)
  · exact Or.inr (Or.inr g.1)
theorem nz (h : Pt S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) (a : ℂ) (ha : a ∈ S p.1) :
    ‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e) := by
  rcases h.cl hp a ha with g | g | g
  · exact g.2
  · exact g.2
  · exact absurd g.1 h0
theorem z3 (h : Pt S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 = 0) (a : ℂ) (ha : a ∈ S p.1) :
    ‖a‖ = Q ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = Q ^ (-(2 * e)) := by
  have := h.he
  rcases h.cl hp a ha with g | g | g
  · exfalso; linarith [g.1]
  · exfalso; linarith [g.1]
  · exact g.2
theorem nz' (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) (a : ℂ)
    (ha : a ∈ S p.1) : ‖a‖ = Q ^ e' ∨ ‖a‖ = Q ^ (-e') := by
  rcases he' with rfl | rfl
  · exact h.nz hp h0 a ha
  · rw [neg_neg]; exact (h.nz hp h0 a ha).symm
theorem ne' (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : e' ≠ 0 := by
  have := h.he
  rcases he' with rfl | rfl <;> intro g <;> linarith
theorem top (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) :
    tens U (cj U) = (Y.filter fun p => p.2 = e').bind (fun p => lev (S p.1) (Q ^ e')) + LevelMultiset S Q Y e' := by
  have h1 := top_level_eq_bind_add_bind (S := S) (Y := Y) h.hQ (h.ne' he') (fun p hp => by
      rcases he' with rfl | rfl
      · exact h.shift hp
      · rw [neg_neg]; rcases h.shift hp with g | g | g
        · exact Or.inr (Or.inl g)
        · exact Or.inl g
        · exact Or.inr (Or.inr g))
    (fun p hp h0 a ha => h.nz' he' hp h0 a ha)
  rw [LevelMultiset, ← h1, h.eq]
  have h2 : tt Q e U = tt Q e' U := by
    rcases he' with rfl | rfl
    · rfl
    · exact (tt_neg Q e U).symm
  rw [h2, lev_y h.hQ (h.ne' he') h.Uu]
theorem inv' (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : Q ^ e' ≠ (Q ^ e')⁻¹ := by
  intro g
  rw [← Real.rpow_neg h.Q0.le] at g
  have := eq_of_rpow_eq_rpow h.hQ g
  apply h.ne' he'; linarith
theorem two (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    S p.1 = sc ((Q ^ e' : ℝ) : ℂ) (lev (S p.1) (Q ^ e')) + sc ((Q ^ (-e') : ℝ) : ℂ) (lev (S p.1) (Q ^ e')) := by
  rw [Real.rpow_neg h.Q0.le]
  refine two_level (h.clo p hp) (Real.rpow_pos_of_pos h.Q0 _) (h.inv' he') fun a ha => ?_
  rw [← Real.rpow_neg h.Q0.le]; exact h.nz' he' hp h0 a ha
theorem rk2 (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    rk p.1 = 2 * (lev (S p.1) (Q ^ e')).card := by
  rw [← h.card p hp]
  refine card_two (h.clo p hp) (Real.rpow_pos_of_pos h.Q0 _) (h.inv' he') fun a ha => ?_
  rw [← Real.rpow_neg h.Q0.le]; exact h.nz' he' hp h0 a ha
theorem cmem (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    (lev (S p.1) (Q ^ e')).card = rk p.1 / 2 := by
  have := h.rk2 he' hp h0; omega
theorem count (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : 9 = HalfRankSum rk Y e' + (LevelMultiset S Q Y e').card := by
  have h1 := congrArg Multiset.card (h.top he')
  rw [card_tens, card_conjMultiset₂, h.U3, Multiset.card_add, Multiset.card_bind] at h1
  have h2 : ((Y.filter fun p => p.2 = e').map (Multiset.card ∘ fun p => lev (S p.1) (Q ^ e'))) =
      (Y.filter fun p => p.2 = e').map fun p => rk p.1 / 2 := by
    apply Multiset.map_congr rfl
    intro p hp
    have h3 := Multiset.mem_filter.1 hp
    exact h.cmem he' h3.1 (by rw [h3.2]; exact h.ne' he')
  rw [h2] at h1
  simpa [HalfRankSum] using h1
theorem card_levelMultiset_neg (h : Pt S rk Q e Y U) : (LevelMultiset S Q Y e).card = (LevelMultiset S Q Y (-e)).card := by
  simp only [LevelMultiset, Multiset.card_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have h1 : Q ^ (2 * -e) = (Q ^ (2 * e))⁻¹ := by
    rw [← Real.rpow_neg h.Q0.le]; congr 1; ring
  simp only [Function.comp]
  rw [h1, card_lev_inv (h.clo p (Multiset.mem_filter.1 hp).1) (Real.rpow_pos_of_pos h.Q0 _)]
end Pt
theorem sum_map_eq_add_filter_three {β : Type} (M : Multiset β) (f : β → ℕ) (P P' P'' : β → Prop) [DecidablePred P] [DecidablePred P']
    [DecidablePred P''] (h : ∀ b ∈ M, (P b ∧ ¬ P' b ∧ ¬ P'' b) ∨ (¬ P b ∧ P' b ∧ ¬ P'' b) ∨ (¬ P b ∧ ¬ P' b ∧ P'' b)) :
    (M.map f).sum = ((M.filter P).map f).sum + ((M.filter P').map f).sum + ((M.filter P'').map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    have ih' := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    rcases h b (Multiset.mem_cons_self b M) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [Multiset.filter_cons_of_pos _ h1, Multiset.filter_cons_of_neg _ h2, Multiset.filter_cons_of_neg _ h3]
      simp only [Multiset.map_cons, Multiset.sum_cons, ih']; ring
    · rw [Multiset.filter_cons_of_neg _ h1, Multiset.filter_cons_of_pos _ h2, Multiset.filter_cons_of_neg _ h3]
      simp only [Multiset.map_cons, Multiset.sum_cons, ih']; ring
    · rw [Multiset.filter_cons_of_neg _ h1, Multiset.filter_cons_of_neg _ h2, Multiset.filter_cons_of_pos _ h3]
      simp only [Multiset.map_cons, Multiset.sum_cons, ih']; ring
namespace Pt
theorem total (h : Pt S rk Q e Y U) : (Y.map fun p => rk p.1).sum = 36 := by
  have h1 := congrArg Multiset.card h.eq
  have h2 : (tt Q e U).card = 6 := by simp [tt, card_sc, h.U3]
  rw [card_tens, card_conjMultiset₂, h2, bY, Multiset.card_bind] at h1
  rw [show (36 : ℕ) = 6 * 6 from rfl, ← h1]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  simp [card_sc, h.card p hp]
theorem sum_rank_eq_two_mul_halfRankSum (h : Pt S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) :
    ((Y.filter fun p => p.2 = e').map fun p => rk p.1).sum = 2 * HalfRankSum rk Y e' := by
  rw [HalfRankSum, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have h3 := Multiset.mem_filter.1 hp
  have := h.rk2 he' h3.1 (by rw [h3.2]; exact h.ne' he')
  have := h.cmem he' h3.1 (by rw [h3.2]; exact h.ne' he')
  omega
theorem noZ (h : Pt S rk Q e Y U) (hz : (LevelMultiset S Q Y e).card = 0) : ∀ p ∈ Y, p.2 ≠ 0 := by
  have he := h.he
  have h1 := h.count (Or.inl rfl)
  have h2 := h.count (e' := -e) (Or.inr rfl)
  have h3 := h.card_levelMultiset_neg
  have h4 := h.total
  rw [sum_map_eq_add_filter_three Y (fun p => rk p.1) (fun p => p.2 = e) (fun p => p.2 = -e) (fun p => p.2 = 0) (fun p hp => by
    rcases h.shift hp with g | g | g <;> rw [g]
    · exact Or.inl ⟨rfl, by intro k; linarith, by intro k; linarith⟩
    · exact Or.inr (Or.inl ⟨by intro k; linarith, rfl, by intro k; linarith⟩)
    · exact Or.inr (Or.inr ⟨by intro k; linarith, by intro k; linarith, rfl⟩)),
    h.sum_rank_eq_two_mul_halfRankSum (Or.inl rfl), h.sum_rank_eq_two_mul_halfRankSum (Or.inr rfl)] at h4
  have h5 : ((Y.filter fun p => p.2 = 0).map fun p => rk p.1).sum = 0 := by omega
  intro p hp h0
  have h6 := Multiset.sum_eq_zero_iff.1 h5 (rk p.1)
    (Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hp, h0⟩))
  exact (h.pos p hp).ne' h6
end Pt
end TensorMultisetLemmas
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorMultisetLemmas

variable (A : Sys)
def F (e : ℝ) (T : A.P → Multiset ℂ) (v : A.P) : ℝ :=
  A.J (fun v => A.q v ^ (2 * e) * dd (lev (T v) (A.q v ^ (2 * e)))) v * A.q v ^ (-1 : ℝ)
theorem q1 (v : A.P) : 1 < A.q v := by linarith [A.plc.1 v]
theorem q0 (v : A.P) : 0 < A.q v := by linarith [A.plc.1 v]
theorem F_nonneg (e : ℝ) (T : A.P → Multiset ℂ) (v : A.P) : 0 ≤ F A e T v := by
  have h := q0 A v
  have h1 := multisetDefect_nonneg (lev (T v) (A.q v ^ (2 * e)))
  unfold F Sys.J
  split_ifs <;> positivity
theorem F_add (e : ℝ) (T T' : A.P → Multiset ℂ) (v : A.P) :
    F A e (fun v => T v + T' v) v ≤ 2 * F A e T v + 2 * F A e T' v := by
  have h := q0 A v
  have h1 := dd_add_le_two_mul_add (lev (T v) (A.q v ^ (2 * e))) (lev (T' v) (A.q v ^ (2 * e)))
  have h2 : 0 < A.q v ^ (2 * e) := Real.rpow_pos_of_pos h _
  have h3 : 0 < A.q v ^ (-1 : ℝ) := Real.rpow_pos_of_pos h _
  unfold F Sys.J
  split_ifs
  · beta_reduce
    rw [lev_add]
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_pos h2 h3).le
    nlinarith [h4]
  · simp
theorem summable_of_three_norm_levels (h2 : MeanA) (ρ : A.C) {e : ℝ} (he : 0 < e)
    (hn : ∀ᶠ v in cofinite, ∀ a ∈ A.sa ρ v, ‖a‖ = A.q v ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = A.q v ^ (-(2 * e)))
    (hc : ∀ᶠ v in cofinite, (A.sa ρ v).card = A.rk ρ) : Summable (F A e (A.sa ρ)) := by
  have hbd : Bd A.q (A.sa ρ) (2 * e) := by
    filter_upwards [hn] with v hv a ha
    have h1 := q1 A v
    rcases hv a ha with g | g | g
    · exact g.le
    · rw [g]; exact Real.one_le_rpow h1.le (by linarith)
    · rw [g]; exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  have m := ((h2 A).2.2 ρ)
  have s1 := m.1 (1 + 2 * e) (by linarith)
  have s2 := m.2.1 (2 * e) (by linarith) hbd (1 + 6 * e) (by linarith)
  have p1 := A.plc.2 (1 + 2 * e) (by linarith)
  have p2 := A.plc.2 (1 + 6 * e) (by linarith)
  have hB := (((s1.mul_left 2).add (p1.mul_left (2 * (A.rk ρ : ℝ) ^ 2))).add (s2.mul_left 2)).add
    (p2.mul_left (2 * (A.rk ρ : ℝ) ^ 2))
  refine Summable.of_norm_bounded_eventually hB ?_
  filter_upwards [hn, hc] with v hv hcv
  have hQ := q1 A v
  have hQ0 := q0 A v
  rw [Real.norm_of_nonneg (F_nonneg A e _ v)]
  set R := A.q v ^ (2 * e) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hQ0 _
  have g1 : 0 < A.q v ^ (-(1 + 2 * e)) := Real.rpow_pos_of_pos hQ0 _
  have g2 : 0 < A.q v ^ (-(1 + 6 * e)) := Real.rpow_pos_of_pos hQ0 _
  have hRp : ∀ k : ℕ, R ^ k = A.q v ^ ((k : ℝ) * (2 * e)) := by
    intro k
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; ring
  have e1 : R * A.q v ^ (-1 : ℝ) = A.q v ^ (-(1 + 2 * e)) * R ^ 2 := by
    rw [hRp, hR, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; congr 1; push_cast; ring
  have e2 : R * A.q v ^ (-1 : ℝ) = A.q v ^ (-(1 + 6 * e)) * R ^ 4 := by
    rw [hRp, hR, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; congr 1; push_cast; ring
  have hn' : ∀ a ∈ A.sa ρ v, ‖a‖ = R ∨ ‖a‖ ≤ 1 := by
    intro a ha
    rcases hv a ha with g | g | g
    · exact Or.inl g
    · exact Or.inr g.le
    · refine Or.inr ?_
      rw [g]; exact Real.rpow_le_one_of_one_le_of_nonpos hQ.le (by linarith)
  have b1 := norm_pw_lev_sq_le_of_norm_le_one hR0 1 hn'
  have b2 := norm_pw_lev_sq_le_of_norm_le_one hR0 2 hn'
  rw [hcv] at b1 b2
  have c1 := mul_le_mul_of_nonneg_left b1 g1.le
  have c2 := mul_le_mul_of_nonneg_left b2 g2.le
  have t1 : (0 : ℝ) ≤ A.q v ^ (-(1 + 2 * e)) * (A.rk ρ : ℝ) ^ 2 := by positivity
  have t2 : (0 : ℝ) ≤ A.q v ^ (-(1 + 6 * e)) * (A.rk ρ : ℝ) ^ 2 := by positivity
  unfold F Sys.J
  by_cases hη : A.η v = -1
  · simp only [if_pos hη, ← hR]
    have d : R * dd (lev (A.sa ρ v) R) * A.q v ^ (-1 : ℝ) =
        A.q v ^ (-(1 + 2 * e)) * ((R ^ 1) ^ 2 * ‖pw (lev (A.sa ρ v) R) 1‖ ^ 2) +
        A.q v ^ (-(1 + 6 * e)) * ((R ^ 2) ^ 2 * ‖pw (lev (A.sa ρ v) R) 2‖ ^ 2) := by
      have : R * dd (lev (A.sa ρ v) R) * A.q v ^ (-1 : ℝ) = (R * A.q v ^ (-1 : ℝ)) * ‖pw (lev (A.sa ρ v) R) 1‖ ^ 2 +
        (R * A.q v ^ (-1 : ℝ)) * ‖pw (lev (A.sa ρ v) R) 2‖ ^ 2 := by unfold dd; ring
      rw [this]
      nth_rw 1 [e1]
      rw [e2]; ring
    rw [d]
    nlinarith [c1, c2]
  · simp only [if_neg hη, zero_mul, mul_zero, add_zero, zero_add]
    nlinarith [t1, t2]
theorem summable_localParameterMultiset (e : ℝ) (M : Multiset A.C) (hM : ∀ ρ ∈ M, Summable (F A e (A.sa ρ))) :
    Summable (F A e (A.localParameterMultiset M)) := by
  induction M using Multiset.induction_on with
  | empty =>
    have : F A e (A.localParameterMultiset 0) = fun _ => 0 := by
      funext v
      simp [F, Sys.localParameterMultiset, Sys.J, lev_zero, dd, pw]
    rw [this]; exact summable_zero
  | cons ρ M ih =>
    have h1 := hM ρ (Multiset.mem_cons_self ρ M)
    have h2 := ih fun c hc => hM c (Multiset.mem_cons_of_mem hc)
    refine Summable.of_nonneg_of_le (F_nonneg A e _) (fun v => ?_) ((h1.mul_left 2).add (h2.mul_left 2))
    have : A.localParameterMultiset (ρ ::ₘ M) = fun v => A.sa ρ v + A.localParameterMultiset M v := by
      funext v; simp [Sys.localParameterMultiset]
    rw [this]
    exact F_add A e _ _ v
end TensorMultisetLemmas
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorMultisetLemmas

variable (A : Sys)
theorem ev_all {P β : Type} {l : Filter P} (M : Multiset β) (f : β → P → Prop) (h : ∀ b ∈ M, ∀ᶠ v in l, f b v) :
    ∀ᶠ v in l, ∀ b ∈ M, f b v := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    have h1 := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    filter_upwards [h b (Multiset.mem_cons_self b M), h1] with v h2 h3 c hc
    rcases Multiset.mem_cons.1 hc with rfl | hc
    · exact h2
    · exact h3 c hc
theorem ent_one_false (h0 : OrdC) (π : A.C)
    (h : Ent A.q fun v => tens (A.sa π v) (cj (A.sa π v))) : False := by
  have h1 := (A.rs π π).1
  rw [if_pos rfl] at h1
  have h2 := (h0 A.P A.q A.plc (fun v => tens (A.sa π v) (cj (A.sa π v))) (fun _ => 0) 1 1 0).2.2.2.2.2.1 h1 h
  omega
theorem neBot (h0 : OrdC) (π : A.C) : (cofinite : Filter A.P).NeBot := by
  by_contra hb
  have hb' : (cofinite : Filter A.P) = ⊥ := not_neBot.1 hb
  obtain ⟨-, -, -, -, -, -, c7, c8, -⟩ := h0 A.P A.q A.plc (fun _ => 0) (fun v => tens (A.sa π v) (cj (A.sa π v))) 1 1 0
  exact ent_one_false A h0 π (c7 c8 (by rw [hb']; exact eventually_bot))
theorem entire_shiftedParameters_of_two_le_rank (h0 : OrdC) (Y : Multiset (A.C × ℝ)) (h : ∀ p ∈ Y, 2 ≤ A.rk p.1) : Ent A.q (A.saI Y) := by
  induction Y using Multiset.induction_on with
  | empty =>
    have : A.saI 0 = fun _ => 0 := by funext v; simp [Sys.saI]
    rw [this]
    exact (h0 A.P A.q A.plc (fun _ => 0) (fun _ => 0) 1 0 0).2.2.2.2.2.2.2.1
  | cons p Y ih =>
    have h1 := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    have h2 := A.ent p.1 (h p (Multiset.mem_cons_self p Y))
    obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := h0 A.P A.q A.plc (fun v => sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (A.saI Y) 1 0 0
    obtain ⟨-, -, -, -, -, -, -, -, -, c10⟩ := h0 A.P A.q A.plc (A.sa p.1) (A.sa p.1) 1 0 0
    have : A.saI (p ::ₘ Y) = fun v => sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v) + A.saI Y v := by
      funext v; simp [Sys.saI]
    rw [this]
    exact c9 (c10 p.2 h2) h1
theorem Nn_eq (n : A.C → ℕ) (hn : n = fun c => A.rk c / 2) (Y : Multiset (A.C × ℝ)) (e : ℝ) :
    ((A.mem Y e).map n).sum = HalfRankSum A.rk Y e := by
  subst hn
  simp [HalfRankSum, Sys.mem, Multiset.map_map, Function.comp_def]
theorem bind_mem (Y : Multiset (A.C × ℝ)) (e : ℝ) (f : A.C → Multiset ℂ) :
    (A.mem Y e).bind f = (Y.filter fun p => p.2 = e).bind fun p => f p.1 := by
  simp [Sys.mem, Multiset.bind_map]
theorem V_eq (Y : Multiset (A.C × ℝ)) (e : ℝ) (v : A.P) :
    lev (A.localParameterMultiset (A.mem Y 0) v) (A.q v ^ (2 * e)) = LevelMultiset (fun ρ => A.sa ρ v) (A.q v) Y e := by
  rw [Sys.localParameterMultiset, lev_bind, bind_mem, LevelMultiset]
def LocalSatakeConditions (ρ : A.C) (v : A.P) : Prop := (A.sa ρ v).card = A.rk ρ ∧ (∀ a ∈ A.sa ρ v, a ≠ 0 ∧ ‖a‖ ^ 2 < A.q v) ∧
    cj (A.sa ρ v) = (A.sa ρ v).map (·⁻¹) ∧ A.sa (A.du ρ) v = cj (A.sa ρ v)
theorem loc' (ρ : A.C) : ∀ᶠ v in cofinite, LocalSatakeConditions A ρ v := by
  filter_upwards [A.loc ρ] with v hv using hv
theorem bd_pure {π : A.C} {e : ℝ} (he : 0 < e) (h : ∀ᶠ v in cofinite, ∃ U, A.Sh π e U 0 v) : Bd A.q (A.sa π) e := by
  filter_upwards [h] with v ⟨U, _, hU, _, hs⟩ a ha
  have hQ := q1 A v
  have hQ0 := q0 A v
  rw [hs, add_zero, Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact (norm_eq_of_mem_scale_unimodular (Real.rpow_pos_of_pos hQ0 _) hU ha).le
  · rw [norm_eq_of_mem_scale_unimodular (Real.rpow_pos_of_pos hQ0 _) hU ha]
    exact Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)
end TensorMultisetLemmas
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open TensorMultisetLemmas
theorem str6 (h0 : OrdC) (h1 : MeanC) (h2 : MeanA) (h4 : TopR) : Str6 := by
  intro A π e hπ
  obtain ⟨he, hU⟩ := hπ
  have := neBot A h0 π
  obtain ⟨Y, hY, hYf⟩ := A.ten π
  have hbd := bd_pure A he hU
  have hx : ∀ p ∈ Y, |p.2| ≤ e := (hYf e he.le).1 hbd
  obtain ⟨U, hUv⟩ : ∃ U : A.P → Multiset ℂ, ∀ᶠ v in cofinite, A.Sh π e (U v) 0 v :=
    ⟨fun v => Classical.epsilon fun U => A.Sh π e U 0 v, by
      filter_upwards [hU] with v hv using Classical.epsilon_spec hv⟩
  have hL := ev_all (Y.map Prod.fst) (fun ρ v => LocalSatakeConditions A ρ v) (fun ρ _ => loc' A ρ)
  have hPt : ∀ᶠ v in cofinite, Pt (fun ρ => A.sa ρ v) A.rk (A.q v) e Y (U v) := by
    filter_upwards [hUv, hL, hY] with v g1 g2 g3
    obtain ⟨c3, cu, -, hs⟩ := g1
    have lc : ∀ p ∈ Y, LocalSatakeConditions A p.1 v := fun p hp => g2 p.1 (Multiset.mem_map_of_mem _ hp)
    refine ⟨q1 A v, he, hx, fun p hp => (lc p hp).2.2.1, fun p hp a ha => ((lc p hp).2.1 a ha).1,
      fun p hp => (lc p hp).1, fun p _ => A.pos p.1, ?_, c3, cu⟩
    have : A.sa π v = tt (A.q v) e (U v) := by rw [hs, add_zero]; rfl
    rw [← this]; exact g3
  obtain ⟨n, hn⟩ : ∃ n : A.C → ℕ, n = fun c => A.rk c / 2 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℕ, r = 9 - HalfRankSum A.rk Y e := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀, hl₀⟩ := (hPt.and hL).exists
  have hVc : ∀ v, Pt (fun ρ => A.sa ρ v) A.rk (A.q v) e Y (U v) →
      (lev (A.localParameterMultiset (A.mem Y 0) v) (A.q v ^ (2 * e))).card = r := by
    intro v h
    have := h.count (Or.inl rfl)
    rw [V_eq]; omega
  have hr : 0 < r := by
    by_contra hr0
    have h3 : r = 0 := by omega
    have h5 := hVc v₀ hv₀
    rw [V_eq, h3] at h5
    have hnz := hv₀.noZ h5
    have hent := entire_shiftedParameters_of_two_le_rank A h0 Y fun p hp => by
      have g1 := hv₀.rk2 (Or.inl rfl) hp (hnz p hp)
      have g2 := hv₀.pos p hp
      omega
    obtain ⟨-, -, -, -, -, -, c7, -⟩ := h0 A.P A.q A.plc (A.saI Y) (fun v => tens (A.sa π v) (cj (A.sa π v))) 1 1 0
    exact ent_one_false A h0 π (c7 hent hY)
  have hsum : r + ((A.mem Y e).map n).sum = 9 := by
    rw [Nn_eq A n hn]
    have := hv₀.count (Or.inl rfl)
    omega
  refine ⟨?_, Y, n, r, U, fun v => lev (A.localParameterMultiset (A.mem Y 0) v) (A.q v ^ (2 * e)), hY,
    fun p hp => (abs_le.1 (hx p hp)).2, hr, hsum, ?_, ?_, ?_⟩
  · have h5 := hVc v₀ hv₀
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (h5 ▸ hr)
    obtain ⟨a, ha, han⟩ := mem_lev hz
    obtain ⟨ρ, hρ, haρ⟩ := Multiset.mem_bind.1 ha
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hρ
    have hpY := (Multiset.mem_filter.1 hp).1
    have lt := ((hl₀ p.1 (Multiset.mem_map_of_mem _ hpY)).2.1 a haρ).2
    have hQ := q1 A v₀
    have hQ0 := q0 A v₀
    have h6 : (A.q v₀ ^ (2 * e)) ^ 2 = A.q v₀ ^ (4 * e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; push_cast; ring
    rw [han, h6] at lt
    have h7 : A.q v₀ ^ (4 * e) < A.q v₀ ^ (1 : ℝ) := by rwa [Real.rpow_one]
    have := (Real.rpow_lt_rpow_left_iff hQ).1 h7
    linarith
  · intro ρ hρ
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hρ
    obtain ⟨hpY, hp2⟩ := Multiset.mem_filter.1 hp
    have hp0 : p.2 ≠ 0 := by rw [hp2]; exact he.ne'
    have hb : Bd A.q (A.sa p.1) e := by
      filter_upwards [hPt] with v h a ha
      have hQ := q1 A v
      rcases h.nz hpY hp0 a ha with g | g
      · exact g.le
      · rw [g]; exact Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)
    have hn' : n p.1 = A.rk p.1 / 2 := by rw [hn]
    have h3 : 3 ≤ n p.1 := by
      rcases h4 A p.1 e he hb with g | g
      · exfalso
        obtain ⟨v, hv, hg⟩ := (hPt.and g).exists
        have g1 : A.rk p.1 = 2 * (lev (A.sa p.1 v) (A.q v ^ e)).card := hv.rk2 (Or.inl rfl) hpY hp0
        have g2 := hv.pos p hpY
        rw [hg] at g1
        simp at g1
        omega
      · obtain ⟨v, hv, hg⟩ := (hPt.and g).exists
        have g1 : (lev (A.sa p.1 v) (A.q v ^ e)).card = A.rk p.1 / 2 := hv.cmem (Or.inl rfl) hpY hp0
        omega
    refine ⟨h3, fun h5 => ⟨he, ?_⟩⟩
    filter_upwards [hPt] with v h
    refine ⟨lev (A.sa p.1 v) (A.q v ^ e), ?_, unimodular_level (Real.rpow_pos_of_pos (q0 A v) _), ?_, ?_⟩
    · have g1 : (lev (A.sa p.1 v) (A.q v ^ e)).card = A.rk p.1 / 2 := h.cmem (Or.inl rfl) hpY hp0
      omega
    · intro a ha; simp at ha
    · rw [add_zero]; exact h.two (Or.inl rfl) hpY hp0
  · filter_upwards [hUv, hPt] with v g1 h
    refine ⟨g1, hVc v h, ?_⟩
    rw [bind_mem, V_eq, add_comm]
    exact (h.top (Or.inl rfl)).symm
  · refine summable_localParameterMultiset A e (A.mem Y 0) fun ρ hρ => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hρ
    obtain ⟨hpY, hp2⟩ := Multiset.mem_filter.1 hp
    refine summable_of_three_norm_levels A h2 p.1 he ?_ ?_
    · filter_upwards [hPt] with v h a ha using h.z3 hpY hp2 a ha
    · filter_upwards [hPt] with v h using h.card p hpY
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace EvenRankFormsCMField
open RamanujanGL6 RamanujanGL6.TensorMultisetLemmas
variable {C : Type}
structure Pn (S : C → Multiset ℂ) (rk : C → ℕ) (Q e : ℝ) (Y : Multiset (C × ℝ)) (U : Multiset ℂ) : Prop where
  hQ : 1 < Q
  he : 0 < e
  hx : ∀ p ∈ Y, |p.2| ≤ e
  clo : ∀ p ∈ Y, IsConjInvClosed (S p.1)
  ne : ∀ p ∈ Y, ∀ a ∈ S p.1, a ≠ 0
  card : ∀ p ∈ Y, (S p.1).card = rk p.1
  pos : ∀ p ∈ Y, 0 < rk p.1
  eq : bY S Q Y = tens (tt Q e U) (cj (tt Q e U))
  Uu : IsUnitaryMultiset U
variable {S : C → Multiset ℂ} {rk : C → ℕ} {Q e : ℝ} {Y : Multiset (C × ℝ)} {U : Multiset ℂ}
namespace Pn
theorem Q0 (h : Pn S rk Q e Y U) : 0 < Q := by linarith [h.hQ]
theorem cl (h : Pn S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (a : ℂ) (ha : a ∈ S p.1) :
    (p.2 = e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨ (p.2 = -e ∧ (‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e))) ∨
      (p.2 = 0 ∧ (‖a‖ = Q ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = Q ^ (-(2 * e)))) := by
  refine classify h.hQ h.he (h.hx p hp) (h.clo p hp) (h.ne p hp) ?_ a ha
  intro b hb
  have h1 : ((Q ^ p.2 : ℝ) : ℂ) * b ∈ bY S Q Y :=
    Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map_of_mem _ hb⟩
  rw [h.eq] at h1
  have h2 := y_norm e h.hQ h.Uu h1
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h.Q0 _).le] at h2
theorem ex (h : Pn S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) : ∃ a, a ∈ S p.1 := by
  apply Multiset.card_pos_iff_exists_mem.1
  rw [h.card p hp]; exact h.pos p hp
theorem shift (h : Pn S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) : p.2 = e ∨ p.2 = -e ∨ p.2 = 0 := by
  obtain ⟨a, ha⟩ := h.ex hp
  rcases h.cl hp a ha with g | g | g
  · exact Or.inl g.1
  · exact Or.inr (Or.inl g.1)
  · exact Or.inr (Or.inr g.1)
theorem nz (h : Pn S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) (a : ℂ) (ha : a ∈ S p.1) :
    ‖a‖ = Q ^ e ∨ ‖a‖ = Q ^ (-e) := by
  rcases h.cl hp a ha with g | g | g
  · exact g.2
  · exact g.2
  · exact absurd g.1 h0
theorem z3 (h : Pn S rk Q e Y U) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 = 0) (a : ℂ) (ha : a ∈ S p.1) :
    ‖a‖ = Q ^ (2 * e) ∨ ‖a‖ = 1 ∨ ‖a‖ = Q ^ (-(2 * e)) := by
  have := h.he
  rcases h.cl hp a ha with g | g | g
  · exfalso; linarith [g.1]
  · exfalso; linarith [g.1]
  · exact g.2
theorem nz' (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) (a : ℂ)
    (ha : a ∈ S p.1) : ‖a‖ = Q ^ e' ∨ ‖a‖ = Q ^ (-e') := by
  rcases he' with rfl | rfl
  · exact h.nz hp h0 a ha
  · rw [neg_neg]; exact (h.nz hp h0 a ha).symm
theorem ne' (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : e' ≠ 0 := by
  have := h.he
  rcases he' with rfl | rfl <;> intro g <;> linarith
theorem top (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) :
    tens U (cj U) = (Y.filter fun p => p.2 = e').bind (fun p => lev (S p.1) (Q ^ e')) + LevelMultiset S Q Y e' := by
  have h1 := top_level_eq_bind_add_bind (S := S) (Y := Y) h.hQ (h.ne' he') (fun p hp => by
      rcases he' with rfl | rfl
      · exact h.shift hp
      · rw [neg_neg]; rcases h.shift hp with g | g | g
        · exact Or.inr (Or.inl g)
        · exact Or.inl g
        · exact Or.inr (Or.inr g))
    (fun p hp h0 a ha => h.nz' he' hp h0 a ha)
  rw [LevelMultiset, ← h1, h.eq]
  have h2 : tt Q e U = tt Q e' U := by
    rcases he' with rfl | rfl
    · rfl
    · exact (tt_neg Q e U).symm
  rw [h2, lev_y h.hQ (h.ne' he') h.Uu]
theorem inv' (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : Q ^ e' ≠ (Q ^ e')⁻¹ := by
  intro g
  rw [← Real.rpow_neg h.Q0.le] at g
  have := eq_of_rpow_eq_rpow h.hQ g
  apply h.ne' he'; linarith
theorem two (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    S p.1 = sc ((Q ^ e' : ℝ) : ℂ) (lev (S p.1) (Q ^ e')) + sc ((Q ^ (-e') : ℝ) : ℂ) (lev (S p.1) (Q ^ e')) := by
  rw [Real.rpow_neg h.Q0.le]
  refine two_level (h.clo p hp) (Real.rpow_pos_of_pos h.Q0 _) (h.inv' he') fun a ha => ?_
  rw [← Real.rpow_neg h.Q0.le]; exact h.nz' he' hp h0 a ha
theorem rk2 (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    rk p.1 = 2 * (lev (S p.1) (Q ^ e')).card := by
  rw [← h.card p hp]
  refine card_two (h.clo p hp) (Real.rpow_pos_of_pos h.Q0 _) (h.inv' he') fun a ha => ?_
  rw [← Real.rpow_neg h.Q0.le]; exact h.nz' he' hp h0 a ha
theorem cmem (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) {p : C × ℝ} (hp : p ∈ Y) (h0 : p.2 ≠ 0) :
    (lev (S p.1) (Q ^ e')).card = rk p.1 / 2 := by
  have := h.rk2 he' hp h0; omega
theorem count (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) : U.card * U.card = HalfRankSum rk Y e' + (LevelMultiset S Q Y e').card := by
  have h1 := congrArg Multiset.card (h.top he')
  rw [card_tens, card_conjMultiset₂, Multiset.card_add, Multiset.card_bind] at h1
  have h2 : ((Y.filter fun p => p.2 = e').map (Multiset.card ∘ fun p => lev (S p.1) (Q ^ e'))) =
      (Y.filter fun p => p.2 = e').map fun p => rk p.1 / 2 := by
    apply Multiset.map_congr rfl
    intro p hp
    have h3 := Multiset.mem_filter.1 hp
    exact h.cmem he' h3.1 (by rw [h3.2]; exact h.ne' he')
  rw [h2] at h1
  simpa [HalfRankSum] using h1
theorem card_levelMultiset_eq_neg (h : Pn S rk Q e Y U) : (LevelMultiset S Q Y e).card = (LevelMultiset S Q Y (-e)).card := by
  simp only [LevelMultiset, Multiset.card_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have h1 : Q ^ (2 * -e) = (Q ^ (2 * e))⁻¹ := by
    rw [← Real.rpow_neg h.Q0.le]; congr 1; ring
  simp only [Function.comp]
  rw [h1, card_lev_inv (h.clo p (Multiset.mem_filter.1 hp).1) (Real.rpow_pos_of_pos h.Q0 _)]
end Pn
namespace Pn
theorem total (h : Pn S rk Q e Y U) : (Y.map fun p => rk p.1).sum = 4 * (U.card * U.card) := by
  have h1 := congrArg Multiset.card h.eq
  have h2 : (tt Q e U).card = 2 * U.card := by simp [tt, card_sc]; ring
  rw [card_tens, card_conjMultiset₂, h2, bY, Multiset.card_bind] at h1
  rw [show 4 * (U.card * U.card) = 2 * U.card * (2 * U.card) by ring, ← h1]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  simp [card_sc, h.card p hp]
theorem sum_rank_eq_two_mul_of_tensorSquareShape (h : Pn S rk Q e Y U) {e' : ℝ} (he' : e' = e ∨ e' = -e) :
    ((Y.filter fun p => p.2 = e').map fun p => rk p.1).sum = 2 * HalfRankSum rk Y e' := by
  rw [HalfRankSum, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have h3 := Multiset.mem_filter.1 hp
  have := h.rk2 he' h3.1 (by rw [h3.2]; exact h.ne' he')
  have := h.cmem he' h3.1 (by rw [h3.2]; exact h.ne' he')
  omega
theorem noZ (h : Pn S rk Q e Y U) (hz : (LevelMultiset S Q Y e).card = 0) : ∀ p ∈ Y, p.2 ≠ 0 := by
  have he := h.he
  have h1 := h.count (Or.inl rfl)
  have h2 := h.count (e' := -e) (Or.inr rfl)
  have h3 := h.card_levelMultiset_eq_neg
  have h4 := h.total
  rw [sum_map_eq_add_filter_three Y (fun p => rk p.1) (fun p => p.2 = e) (fun p => p.2 = -e) (fun p => p.2 = 0) (fun p hp => by
    rcases h.shift hp with g | g | g <;> rw [g]
    · exact Or.inl ⟨rfl, by intro k; linarith, by intro k; linarith⟩
    · exact Or.inr (Or.inl ⟨by intro k; linarith, rfl, by intro k; linarith⟩)
    · exact Or.inr (Or.inr ⟨by intro k; linarith, by intro k; linarith, rfl⟩)),
    h.sum_rank_eq_two_mul_of_tensorSquareShape (Or.inl rfl), h.sum_rank_eq_two_mul_of_tensorSquareShape (Or.inr rfl)] at h4
  have h5 : ((Y.filter fun p => p.2 = 0).map fun p => rk p.1).sum = 0 := by omega
  intro p hp h0
  have h6 := Multiset.sum_eq_zero_iff.1 h5 (rk p.1)
    (Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hp, h0⟩))
  exact (h.pos p hp).ne' h6
end Pn
theorem q0' (A : Sys) (v : A.P) (e : ℝ) : 0 < A.q v ^ e := Real.rpow_pos_of_pos (q0 A v) e
theorem tt_of_count {T : Multiset ℂ} {Q e : ℝ} {r : ℕ} (hQ : 1 < Q) (he : 0 < e) (hc : IsConjInvClosed T) (hk : T.card = 2 * (r + 1))
    (h : r < (T.filter fun a => ‖a‖ = Q ^ e).card) :
    T = tt Q e (lev T (Q ^ e)) ∧ ∀ z ∈ T, ‖z‖ = Q ^ e ∨ ‖z‖ = (Q ^ e)⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  have x1 : 1 < Q ^ e := Real.one_lt_rpow hQ he
  have x0 : 0 < Q ^ e := by linarith
  have hx : Q ^ e ≠ (Q ^ e)⁻¹ := fun g => by
    have := inv_lt_one_of_one_lt₀ x1
    linarith
  have c1 : (lev T (Q ^ e)).card = (T.filter fun a => ‖a‖ = Q ^ e).card := by simp [lev]
  have c2 : (lev T (Q ^ e)⁻¹).card = (T.filter fun a => ‖a‖ = (Q ^ e)⁻¹).card := by simp [lev]
  have c3 := card_lev_inv hc x0
  have c4 := congrArg Multiset.card (Multiset.filter_add_not (fun z => ‖z‖ = Q ^ e) T)
  rw [Multiset.card_add] at c4
  have le : (T.filter fun z => ‖z‖ = (Q ^ e)⁻¹) ≤ T.filter fun z => ¬ ‖z‖ = Q ^ e :=
    Multiset.monotone_filter_right T fun z g g' => hx (g'.symm.trans g)
  have eq : (T.filter fun z => ‖z‖ = (Q ^ e)⁻¹) = T.filter fun z => ¬ ‖z‖ = Q ^ e :=
    Multiset.eq_of_le_of_card_le le (by omega)
  have hn : ∀ z ∈ T, ‖z‖ = Q ^ e ∨ ‖z‖ = (Q ^ e)⁻¹ := fun z hz => by
    by_cases g : ‖z‖ = Q ^ e
    · exact Or.inl g
    · have : z ∈ T.filter fun z => ‖z‖ = (Q ^ e)⁻¹ := by
        rw [eq]; exact Multiset.mem_filter.2 ⟨hz, g⟩
      exact Or.inr (Multiset.mem_filter.1 this).2
  refine ⟨?_, hn⟩
  rw [tt, Real.rpow_neg hQ0.le]
  exact two_level hc x0 hx hn
theorem pure_lt (h0 : OrdC) (A : Sys) {π : A.C} {e : ℝ} {r : ℕ} (he : 0 < e) (hk : A.rk π = 2 * (r + 1))
    (h : ∀ᶠ v in cofinite, r < ((A.sa π v).filter fun a => ‖a‖ = A.q v ^ e).card) : e < 1 / 4 ∧ Bd A.q (A.sa π) e := by
  have := neBot A h0 π
  have hT : ∀ᶠ v in cofinite, A.sa π v = tt (A.q v) e (lev (A.sa π v) (A.q v ^ e)) ∧
      ∀ z ∈ A.sa π v, ‖z‖ = A.q v ^ e ∨ ‖z‖ = (A.q v ^ e)⁻¹ := by
    filter_upwards [h, loc' A π] with v g1 g2
    exact tt_of_count (q1 A v) he g2.2.2.1 (g2.1.trans hk) g1
  have hbd : Bd A.q (A.sa π) e := by
    filter_upwards [hT] with v g z hz
    have x1 : 1 < A.q v ^ e := Real.one_lt_rpow (q1 A v) he
    rcases g.2 z hz with g | g
    · exact g.le
    · rw [g]; linarith [inv_lt_one_of_one_lt₀ x1]
  refine ⟨?_, hbd⟩
  obtain ⟨Y, hY, hYf⟩ := A.ten π
  have hx : ∀ p ∈ Y, |p.2| ≤ e := (hYf e he.le).1 hbd
  have hL := ev_all (Y.map Prod.fst) (fun ρ v => LocalSatakeConditions A ρ v) (fun ρ _ => loc' A ρ)
  have hPt : ∀ᶠ v in cofinite, Pn (fun ρ => A.sa ρ v) A.rk (A.q v) e Y (lev (A.sa π v) (A.q v ^ e)) := by
    filter_upwards [hT, hL, hY] with v g1 g2 g3
    have lc : ∀ p ∈ Y, LocalSatakeConditions A p.1 v := fun p hp => g2 p.1 (Multiset.mem_map_of_mem _ hp)
    refine ⟨q1 A v, he, hx, fun p hp => (lc p hp).2.2.1, fun p hp a ha => ((lc p hp).2.1 a ha).1,
      fun p hp => (lc p hp).1, fun p _ => A.pos p.1, ?_, unimodular_level (q0' A v e)⟩
    rw [← g1.1]; exact g3
  obtain ⟨v₀, hv₀, hl₀⟩ := (hPt.and hL).exists
  by_cases hz : (LevelMultiset (fun ρ => A.sa ρ v₀) (A.q v₀) Y e).card = 0
  · exfalso
    have hnz := hv₀.noZ hz
    have hent := entire_shiftedParameters_of_two_le_rank A h0 Y fun p hp => by
      have g1 := hv₀.rk2 (Or.inl rfl) hp (hnz p hp)
      have g2 := hv₀.pos p hp
      omega
    obtain ⟨-, -, -, -, -, -, c7, -⟩ := h0 A.P A.q A.plc (A.saI Y) (fun v => tens (A.sa π v) (cj (A.sa π v))) 1 1 0
    exact ent_one_false A h0 π (c7 hent hY)
  · obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hz)
    obtain ⟨p, hp, hzp⟩ := Multiset.mem_bind.1 hz
    obtain ⟨a, ha, han⟩ := mem_lev hzp
    have lt := ((hl₀ p.1 (Multiset.mem_map_of_mem _ (Multiset.mem_filter.1 hp).1)).2.1 a ha).2
    have hQ := q1 A v₀
    have hQ0 := q0 A v₀
    have h6 : (A.q v₀ ^ (2 * e)) ^ 2 = A.q v₀ ^ (4 * e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; push_cast; ring
    rw [han, h6] at lt
    have h7 : A.q v₀ ^ (4 * e) < A.q v₀ ^ (1 : ℝ) := by rwa [Real.rpow_one]
    have := (Real.rpow_lt_rpow_left_iff hQ).1 h7
    linarith
end EvenRankFormsCMField
end CyclicBaseChange
end
end
