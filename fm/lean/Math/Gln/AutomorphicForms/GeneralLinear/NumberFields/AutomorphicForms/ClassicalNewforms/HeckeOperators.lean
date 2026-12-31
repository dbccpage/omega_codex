import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.HeckeAdjoint

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

variable {κ : ArchimedeanType} {N : ℕ} {χ : DirichletCharacter ℂ N} {f g h : ℍ → ℂ} {p : ℕ}

lemma chi_norm (hp : p.Prime) (hN : ¬p ∣ N) : ‖χ p‖ = 1 := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_prime_iff_not_dvd hp).2 hN
  rw [← hu]; exact χ.unit_norm_eq_one u
lemma chi_ne (hp : p.Prime) (hN : ¬p ∣ N) : χ p ≠ 0 := fun h => by simpa [h] using chi_norm (χ := χ) hp hN

lemma root_lt {a c z : ℂ} {r : ℝ} (hr : 1 < r) (hc : ‖c‖ = 1) (e : a = c * conj a) (ha : r * ‖a‖ < r * r + 1) (hz : z ^ 2 - a * z + c = 0) : ‖z‖ < r := by
  by_contra! h
  have cc : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; simp
  have zz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hz' := congrArg conj hz
  simp only [map_add, map_sub, map_pow, map_mul, map_zero] at hz'
  have n1 : z * conj z - 1 ≠ 0 := by
    rw [zz, sub_ne_zero]; norm_cast; nlinarith
  have e1 : z = c * conj z := by
    apply mul_left_cancel₀ n1
    linear_combination conj z * hz - c * z * hz' + z * conj z * e + z * cc
  have e2 : a * conj z = ((‖z‖ ^ 2 + 1 : ℝ) : ℂ) := by
    rw [ofReal_add, ← zz, ofReal_one]
    linear_combination conj z * e - c * hz' - conj z * e1 + cc
  have := congrArg norm e2
  rw [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg (by positivity)] at this
  have h1 : r * ‖a‖ * ‖z‖ < (r * r + 1) * ‖z‖ := mul_lt_mul_of_pos_right ha (by linarith)
  rw [mul_assoc, this] at h1
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ r * ‖z‖ - 1 by nlinarith)]

variable [hκ : H κ]
lemma act_om_mem_S_inv (hN : 0 < N) (a : f ∈ S κ χ) : act κ f (om N) ∈ S κ χ⁻¹ := (form_iff hN).1 ((hκ.level N χ hN).2.2 f ((form_iff hN).2 a)).2.1
lemma J_S (hN : 0 < N) (a : f ∈ S κ χ) : act κ f (dg (-1) 1) ∈ S κ χ⁻¹ := (form_iff hN).1 ((hκ.level N χ hN).2.2 f ((form_iff hN).2 a)).2.2.1

lemma hecke_act_frickeMatrix_of_eigen (hN0 : 0 < N) (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) {x : ℂ} (e : hecke κ χ f p = x • f) :
    hecke κ χ⁻¹ (act κ f (om N)) p = conj x • act κ f (om N) := by
  by_cases h0 : f = 0
  · subst h0; rw [act_zero, smul_zero]; exact map_zero (T κ χ⁻¹ p)
  have a' := act_om_mem_S_inv hN0 a
  have k : ∀ g' ∈ S κ χ⁻¹, ip κ g' (hecke κ χ⁻¹ (act κ f (om N)) p) = conj x * ip κ g' (act κ f (om N)) := by
    intro g' b'
    have b := act_om_mem_S_inv hN0 (act_om_mem_S_inv hN0 (act_om_mem_S_inv hN0 b'))
    simp only [inv_inv] at b
    have hn : (N : ℚ) ≠ 0 := by positivity
    have eg : act κ (act κ (act κ (act κ g' (om N)) (om N)) (om N)) (om N) = g' := by
      rw [← act_mul, ← act_mul, ← act_mul, show om N * (om N * (om N * om N)) = dg (N * N) (N * N) by simp [om, dg], act_sc _ (by positivity)] <;> simp [hn]
    generalize act κ (act κ (act κ g' (om N)) (om N)) (om N) = g at b eg
    subst eg
    have d : 0 < (om N).det := by simpa using hN0
    have k1 := (key hp a').2 _ b'
    rw [← act_mul f (by simp [hn, hp.ne_zero]), show om N * dg 1 p = dg p 1 * om N by simp [om, dg], act_mul f (by simp [hn, hp.ne_zero]),
      peterssonInner_act_act b.1 (act_V a.1 (by simp [hp.ne_zero])) d] at k1
    have k2 := (key hp a).2 _ b
    rw [ip_act_dg_swap hp hN a b, e, peterssonInner_smul_right _ b.1 a.1] at k2
    rw [peterssonInner_act_act b.1 a.1 d]
    refine mul_left_cancel₀ (mul_ne_zero (sq_pos hp.pos) (chi_ne (χ := χ) hp hN)) ?_
    linear_combination χ p * k1 - k2 + √(p : ℝ) * ip κ g f * eig_conj hp hN a h0 e
  have m := sub_mem (T_S hp a') (Submodule.smul_mem _ (conj x) a')
  refine sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero₂ m.1 ?_)
  rw [peterssonInner_sub_right (T_S hp a').1 (Submodule.smul_mem _ _ a'.1) m.1, k _ m, peterssonInner_smul_right _ m.1 a'.1, sub_self]

lemma eig_K (hN0 : 0 < N) (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) {x : ℂ} (e : hecke κ χ f p = x • f) :
    hecke κ χ (act κ f (om N * dg (-1) 1)) p = x • act κ f (om N * dg (-1) 1) := by
  have : NeZero N := ⟨hN0.ne'⟩
  have e' := hecke_act_frickeMatrix_of_eigen hN0 hp hN a e
  have c := S_ex (act_om_mem_S_inv hN0 a)
  rw [act_mul f (by simp [hN0.ne'])]
  generalize act κ f (om N) = g at *
  have c' := ex_J (ex_T (χ := χ⁻¹) hp.pos c)
  rw [e', act_smul' _ _ (by simp), conj_conj] at c'
  refine ex_ext (ex_T hp.pos (ex_J c)) ?_
  convert c' using 1
  ext n
  refine mul_left_cancel₀ (sq_pos hp.pos) ?_
  have := congrArg conj (sqrt_mul_heckeOperatorOnCoeffs hp.pos (χ⁻¹ p) (co κ g) n)
  rw [map_mul, conj_ofReal] at this
  rw [sqrt_mul_heckeOperatorOnCoeffs hp.pos]
  refine Eq.trans ?_ this.symm
  split_ifs <;> simp [← MulChar.star_apply']

lemma not_mult (hp : p.Prime) (a : f ∈ S κ χ) {x : ℂ} (e : act κ f (dg 1 p) = x • f) : f = 0 := by
  have e' := congrArg (act κ · (dg p 1)) e
  simp only [act_diagonal_act_diagonal_eq_self hp.pos] at e'
  rw [act_smul _ _ (by simpa using hp.pos)] at e'
  have c := S_ex a
  have c' := ex_smul x (ex_B hp.pos c)
  rw [← e'] at c'
  have r := co_eq c'
  suffices co κ f = 0 from ex_ext (this ▸ c) ex_zero
  ext n
  induction' hn : n.natAbs using Nat.strong_induction_on with m ih generalizing n
  by_cases h0 : n = 0
  · rw [h0]; exact c.1
  rw [r]
  show x * (if (p : ℤ) ∣ n then co κ f (n / p) else 0) = 0
  split_ifs with h
  · rw [ih (n / p).natAbs _ _ rfl]; · simp
    rw [← hn, Int.natAbs_ediv_of_dvd h, Int.natAbs_natCast]
    exact Nat.div_lt_self (by positivity) hp.one_lt
  · simp

lemma eig_lt (hp : p.Prime) (a : f ∈ S κ χ) (h0 : f ≠ 0) {x : ℂ} (e : hecke κ χ f p = x • f) : √(p : ℝ) * ‖x‖ < (if p ∣ N then p else p + 1 : ℕ) := by
  have k := (key hp a).2 _ a
  have n0 : 0 < (if p ∣ N then p else p + 1 : ℕ) := by have := hp.pos; split_ifs <;> omega
  generalize (if p ∣ N then p else p + 1 : ℕ) = ν at *
  have n1 : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  have b : act κ f (dg 1 p) ∈ V κ := act_V a.1 (by simp [hp.ne_zero])
  have u := peterssonInner_act_act a.1 a.1 (x := dg 1 p) (by simpa using hp.pos)
  rw [e, peterssonInner_smul_right _ a.1 a.1] at k
  obtain ⟨y, hy⟩ : ∃ y : ℂ, √(p : ℝ) * x = ν * y := ⟨√(p : ℝ) * x / ν, by field_simp⟩
  have k1 : ip κ f (act κ f (dg 1 p)) = y * ip κ f f := mul_left_cancel₀ n1 (by linear_combination ip κ f f * hy - k)
  have s := Submodule.smul_mem _ y a.1
  have m := sub_mem b s
  have k2 : ip κ (act κ f (dg 1 p) - y • f) (act κ f (dg 1 p) - y • f) = ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * ip κ f f := by
    rw [peterssonInner_sub_left b s m, peterssonInner_smul_left₂ _ a.1 m, peterssonInner_sub_right b s a.1, peterssonInner_sub_right b s b, peterssonInner_smul_right _ a.1 a.1, peterssonInner_smul_right _ b a.1, ← conj_peterssonInner b a.1, k1, u,
      map_mul, conj_peterssonInner a.1 a.1, ← normSq_eq_norm_sq, ofReal_sub, ← mul_conj]
    simp; ring
  have p1 : 0 < (ip κ f f).re := (peterssonInner_self_re_nonneg a.1).lt_of_ne fun h => h0 (eq_zero_of_ip_self_eq_zero₂ a.1 (Complex.ext h.symm (conj_eq_iff_im.1 (conj_peterssonInner a.1 a.1))))
  have p2 := peterssonInner_self_re_nonneg m
  rw [k2, re_ofReal_mul] at p2
  have p3 : 1 - ‖y‖ ^ 2 ≠ 0 := fun h => h0 (not_mult hp a (sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero₂ m (by rw [k2, h]; simp))))
  have p4 : ‖y‖ < 1 := by
    have := (nonneg_of_mul_nonneg_left p2 p1).lt_of_ne p3.symm
    nlinarith [norm_nonneg y]
  have := congrArg norm hy
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast] at this
  rw [this]
  exact mul_lt_of_lt_one_right (by positivity) p4

lemma hecke_step (hN0 : 0 < N) : St_hecke κ χ := by
  intro f p a hp
  rw [form_iff hN0] at a
  refine ⟨(form_iff hN0).2 (T_S hp a), fun n => ?_, fun hN g b => adj hp hN a ((form_iff hN0).1 b), fun x e => ⟨fun hN => eig_K hN0 hp hN a e, fun h0 z hz => ?_⟩⟩
  · rw [co_eq (ex_T hp.pos (S_ex a)), sqrt_mul_heckeOperatorOnCoeffs hp.pos]
  have l := eig_lt hp a h0 e
  have s := Real.mul_self_sqrt (p.cast_nonneg (α := ℝ))
  have r1 : 1 < √(p : ℝ) := Real.lt_sqrt_of_sq_lt (by simpa using hp.one_lt)
  by_cases hN : p ∣ N
  · rw [χ.map_nonunit (fun h => (ZMod.isUnit_prime_iff_not_dvd hp).1 h hN)] at hz
    simp only [hN, ite_true] at l
    rcases mul_eq_zero.1 (show z * (z - x) = 0 by linear_combination hz) with h | h
    · rw [h, norm_zero]; linarith
    · rw [sub_eq_zero.1 h]; exact lt_of_mul_lt_mul_left (l.trans_eq s.symm) (by positivity)
  · refine root_lt r1 (chi_norm hp hN) (eig_conj hp hN a h0 e) ?_ hz
    rw [s]; simpa [hN] using l

end GeneralLinearForms.ClassicalNewforms.Hecke

theorem GeneralLinearForms.ClassicalNewforms.s_hecke (h1 : ∀ κ, St_space κ) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) (h5 : ∀ κ, PeterssonInnerProductCore κ) (h6 : All St_level) : All St_hecke := fun κ _ _ hN =>
  have : Hecke.H κ := ⟨h1 κ, h3 κ, h4 κ, h5 κ, h6 κ⟩
  Hecke.hecke_step hN
