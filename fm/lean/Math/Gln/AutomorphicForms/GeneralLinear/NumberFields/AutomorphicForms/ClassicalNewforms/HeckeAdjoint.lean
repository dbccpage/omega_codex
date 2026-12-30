import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.HeckeCommutation

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

variable {κ : ArchimedeanType} {N : ℕ} {χ : DirichletCharacter ℂ N} {f g h : ℍ → ℂ} {p : ℕ}

def U (p : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | (p : ℤ) ∣ γ 0 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (hb.mul_left _) (ha.mul_right _)
  inv_mem' {a} ha := by
    show (p : ℤ) ∣ (a⁻¹).1 0 1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simpa using ha
lemma mem_U (a b : SL(2, ℤ)) : a * b⁻¹ ∈ U p ↔ (p : ℤ) ∣ a 0 1 * b 0 0 - a 0 0 * b 0 1 := by
  show (p : ℤ) ∣ (a * b⁻¹).1 0 1 ↔ _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_neg_add]

lemma trace {ι} [Fintype ι] (r : ι → SL(2, ℤ)) (r1 : ∀ i, r i ∈ Gamma0 N ∧ r i 1 1 = 1) (ex : ∀ γ ∈ Gamma0 N, ∃ i, γ * (r i)⁻¹ ∈ U p)
    (inj : ∀ i j, r i * (r j)⁻¹ ∈ U p → i = j) (hh : ∀ δ ∈ Gamma0 N, δ ∈ U p → h ∣[κ.k] δ = χ (δ 1 1) • h) :
    ∀ γ ∈ Gamma0 N, (∑ i, h ∣[κ.k] r i) ∣[κ.k] γ = χ (γ 1 1) • ∑ i, h ∣[κ.k] r i := by
  intro γ hγ
  choose s hs using fun i => ex (r i * γ) (mul_mem (r1 i).1 hγ)
  have si : Function.Injective s := fun i j e => inj i j (by
    have := mul_mem (hs i) (inv_mem (hs j))
    rw [e] at this; simpa [mul_assoc] using this)
  rw [SlashAction.sum_slash, ← (Equiv.ofBijective s si.bijective_of_finite).sum_comp fun i => h ∣[κ.k] r i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : r i * γ * (r (s i))⁻¹ ∈ Gamma0 N := mul_mem (mul_mem (r1 i).1 hγ) (inv_mem (r1 _).1)
  have e : (((r i * γ * (r (s i))⁻¹) 1 1 : ℤ) : ZMod N) = γ 1 1 := by
    have e1 := (Gamma0Map N).map_mul ⟨_, m⟩ ⟨_, (r1 (s i)).1⟩
    have e2 := (Gamma0Map N).map_mul ⟨_, (r1 i).1⟩ ⟨_, hγ⟩
    simp only [Gamma0Map, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, inv_mul_cancel_right, (r1 _).2, Int.cast_one, one_mul, mul_one] at e1 e2
    exact e1.symm.trans e2
  rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (r i * γ) (r (s i)), SlashAction.slash_mul, hh _ m (hs i), e, ModularForm.SL_smul_slash]
  rfl

def tj (j : ℤ) : SL(2, ℤ) := ⟨!![1, j; 0, 1], by simp⟩
lemma cast_translation_eq_upperUnipotent (j : ℕ) : q (tj j) = up j := by ext i j; fin_cases i <;> fin_cases j <;> simp [up, q, tj]
lemma exists_mul_translation_inv_mem (hp : p.Prime) (γ : SL(2, ℤ)) (h : ¬(p : ℤ) ∣ γ 0 0) : ∃ j : Fin p, γ * (tj (j : ℕ))⁻¹ ∈ U p := by
  have := Fact.mk hp
  refine ⟨⟨((γ 0 1 : ZMod p) / γ 0 0).val, ZMod.val_lt _⟩, ?_⟩
  rw [mem_U, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simp [tj, mul_div_cancel₀ _ h]
lemma eq_of_translation_mul_inv_mem (i j : Fin p) (h : tj (i : ℕ) * (tj (j : ℕ))⁻¹ ∈ U p) : i = j := by
  rw [mem_U] at h
  have : j.1 ≡ i.1 [MOD p] := by rw [Nat.modEq_iff_dvd]; simpa [tj] using h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this j.2 i.2).symm
lemma translation_mem_Gamma0 (j : ℤ) : tj j ∈ Gamma0 N ∧ tj j 1 1 = 1 := ⟨Gamma0_mem.2 (by simp [tj]), by simp [tj]⟩

variable [hκ : H κ]
lemma A_fix (hp : 0 < p) (a : f ∈ S κ χ) : ∀ δ ∈ Gamma0 N, δ ∈ U p → act κ f (dg 1 p) ∣[κ.k] δ = χ (δ 1 1) • act κ f (dg 1 p) := by
  rintro δ h0 ⟨b, hb⟩
  have d := δ.det_coe
  rw [Matrix.det_fin_two] at d
  let δ' : SL(2, ℤ) := ⟨!![δ 0 0, b; p * δ 1 0, δ 1 1], by rw [Matrix.det_fin_two_of]; rw [hb] at d; linear_combination d⟩
  have e : dg 1 p * q δ = q δ' * dg 1 p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dg, q, δ', Matrix.mul_apply, Fin.sum_univ_two, hb, mul_comm]
  have m : δ' ∈ Gamma0 N := Gamma0_mem.2 (by simp [δ', Gamma0_mem.1 h0])
  rw [← act_q, ← act_mul f (by simp [q_det, hp.ne']), e, act_mul f (by simp [q_det, hp.ne']), act_q, a.2 _ m, act_smul _ _ (by simpa using hp)]
  rfl
lemma sum_act_diagMatrix_slash_translation (hp : 0 < p) (f) : ∑ j : Fin p, act κ f (dg 1 p) ∣[κ.k] tj (j : ℕ) = ∑ j ∈ .range p, act κ f (dg 1 p * up j) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← act_q, cast_translation_eq_upperUnipotent, act_mul f (by simp [hp.ne'])]
lemma ex_g0 (hp : p.Prime) (hN : ¬p ∣ N) : ∃ γ : SL(2, ℤ), (γ ∈ Gamma0 N ∧ γ 1 1 = 1) ∧ (p : ℤ) ∣ γ 0 0 ∧ ¬(p : ℤ) ∣ γ 0 1 ∧
    ∀ f ∈ S κ χ, act κ f (dg 1 p) ∣[κ.k] γ = χ p • act κ f (dg p 1) := by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  let γ : SL(2, ℤ) := ⟨!![p * x, -y; N, 1], by rw [Matrix.det_fin_two_of]; linear_combination e⟩
  let δ : SL(2, ℤ) := ⟨!![x, -y; N, p], by rw [Matrix.det_fin_two_of]; linear_combination e⟩
  refine ⟨γ, ⟨Gamma0_mem.2 (by simp [γ]), by simp [γ]⟩, by simp [γ], fun h => ?_, fun f a => ?_⟩
  · have h : (p : ℤ) ∣ y := by simpa [γ] using h
    have : (p : ℤ) ∣ 1 := e ▸ dvd_add (dvd_mul_left _ _) (h.mul_right _)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  · have e : dg 1 p * q γ = q δ * dg p 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [dg, q, δ, γ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [← act_q, ← act_mul f (by simp [q_det, hp.ne_zero]), e, act_mul f (by simp [q_det, hp.ne_zero]), act_q,
      a.2 _ (Gamma0_mem.2 (by simp [δ])), act_smul _ _ (by simpa using hp.pos)]
    simp [δ]
lemma peterssonInner_slash_right (a : g ∈ S κ χ) (b : h ∈ V κ) {γ : SL(2, ℤ)} (r : γ ∈ Gamma0 N ∧ γ 1 1 = 1) : ip κ g (h ∣[κ.k] γ) = ip κ g h := by
  rw [← peterssonInner_act_act a.1 b (x := q γ) (by simp [q_det]), act_q, act_q, a.2 _ r.1, r.2]; simp

lemma key (hp : p.Prime) (a : f ∈ S κ χ) : hecke κ χ f p ∈ S κ χ ∧
    ∀ g ∈ S κ χ, √(p : ℝ) * ip κ g (hecke κ χ f p) = (if p ∣ N then p else p + 1 : ℕ) * ip κ g (act κ f (dg 1 p)) := by
  have hV : act κ f (dg 1 p) ∈ V κ := act_V a.1 (by simp [hp.ne_zero])
  have hV' (γ : SL(2, ℤ)) : act κ f (dg 1 p) ∣[κ.k] γ ∈ V κ := act_q _ γ ▸ act_V hV (by simp [q_det])
  suffices ∃ (ι : Type) (_ : Fintype ι) (r : ι → SL(2, ℤ)), (∀ i, r i ∈ Gamma0 N ∧ r i 1 1 = 1) ∧ (∀ γ ∈ Gamma0 N, ∃ i, γ * (r i)⁻¹ ∈ U p) ∧
      (∀ i j, r i * (r j)⁻¹ ∈ U p → i = j) ∧ Fintype.card ι = (if p ∣ N then p else p + 1) ∧
      (√(p : ℝ) : ℂ) • hecke κ χ f p = ∑ i, act κ f (dg 1 p) ∣[κ.k] r i by
    obtain ⟨ι, _, r, r1, r2, r3, r4, r5⟩ := this
    have m : (√(p : ℝ) : ℂ) • hecke κ χ f p ∈ S κ χ := r5 ▸ ⟨sum_mem fun i _ => hV' _, trace r r1 r2 r3 (A_fix hp.pos a)⟩
    rw [Submodule.smul_mem_iff _ (sq_pos hp.pos)] at m
    refine ⟨m, fun g b => ?_⟩
    rw [← peterssonInner_smul_right _ b.1 m.1, r5, peterssonInner_sum_right _ _ (fun i => hV' _) b.1, ← r4]
    simp [peterssonInner_slash_right b hV (r1 _)]
  by_cases hN : p ∣ N
  · refine ⟨Fin p, inferInstance, fun j => tj (j : ℕ), fun j => translation_mem_Gamma0 _, fun γ hγ => exists_mul_translation_inv_mem hp γ fun h => ?_, eq_of_translation_mul_inv_mem, by simp [hN], ?_⟩
    · have d := γ.det_coe
      rw [Matrix.det_fin_two] at d
      have c : (p : ℤ) ∣ γ 1 0 := (Int.natCast_dvd_natCast.2 hN).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγ)
      have : (p : ℤ) ∣ 1 := d ▸ dvd_sub (h.mul_right _) (c.mul_left _)
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
    · rw [hecke_eq f hp.pos, sum_act_diagMatrix_slash_translation hp.pos, χ.map_nonunit (fun h => (ZMod.isUnit_prime_iff_not_dvd hp).1 h hN), zero_smul, zero_add]
  · obtain ⟨γ0, g1, g2, g3, g4⟩ := ex_g0 (κ := κ) (χ := χ) hp hN
    have n (j : ℤ) : tj j * γ0⁻¹ ∉ U p := by
      rw [mem_U]; intro h
      exact g3 (by simpa [tj] using (dvd_sub_right (g2.mul_left _)).1 h)
    refine ⟨Option (Fin p), inferInstance, fun j => j.elim γ0 fun j => tj (j : ℕ), ?_, fun γ hγ => ?_, ?_, by simp [hN], ?_⟩
    · rintro (_ | j)
      exacts [g1, translation_mem_Gamma0 _]
    · by_cases h : (p : ℤ) ∣ γ 0 0
      · exact ⟨none, (mem_U _ _).2 (dvd_sub (g2.mul_left _) (h.mul_right _))⟩
      · obtain ⟨j, hj⟩ := exists_mul_translation_inv_mem hp γ h
        exact ⟨some j, hj⟩
    · rintro (_ | i) (_ | j) h
      · rfl
      · exact (n j (by simpa using inv_mem h)).elim
      · exact (n i h).elim
      · exact congrArg _ (eq_of_translation_mul_inv_mem i j h)
    · rw [hecke_eq f hp.pos, Fintype.sum_option, ← sum_act_diagMatrix_slash_translation hp.pos, ← g4 f a]; rfl
lemma T_S (hp : p.Prime) (a : f ∈ S κ χ) : hecke κ χ f p ∈ S κ χ := (key hp a).1
lemma ip_act_dg_swap (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) (b : g ∈ S κ χ) : ip κ g (act κ f (dg 1 p)) = χ p * ip κ g (act κ f (dg p 1)) := by
  obtain ⟨γ0, g1, -, -, g4⟩ := ex_g0 (κ := κ) (χ := χ) hp hN
  rw [← peterssonInner_slash_right b (act_V a.1 (by simp [hp.ne_zero])) g1, g4 f a, peterssonInner_smul_right _ b.1 (act_V a.1 (by simp [hp.ne_zero]))]
lemma act_diag_act_diag_eq_self (hp : 0 < p) (f) : act κ (act κ f (dg p 1)) (dg 1 p) = f := by
  rw [← act_mul f (by simp [hp.ne']), show dg p 1 * dg 1 p = dg p p by simp [dg], act_sc f (by simpa using hp)]
lemma act_diagonal_act_diagonal_eq_self (hp : 0 < p) (f) : act κ (act κ f (dg 1 p)) (dg p 1) = f := by
  rw [← act_mul f (by simp [hp.ne']), show dg 1 p * dg p 1 = dg p p by simp [dg], act_sc f (by simpa using hp)]
lemma adj (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) (b : g ∈ S κ χ) : ip κ g (hecke κ χ f p) = χ p * ip κ (hecke κ χ g p) f := by
  refine mul_left_cancel₀ (sq_pos hp.pos) ?_
  have := congrArg conj ((key hp b).2 f a)
  rw [map_mul, map_mul, conj_ofReal, conj_natCast, conj_peterssonInner (T_S hp b).1 a.1, conj_peterssonInner (act_V b.1 (by simp [hp.ne_zero])) a.1] at this
  rw [(key hp a).2 g b, mul_left_comm, this, ip_act_dg_swap hp hN a b, ← peterssonInner_act_act b.1 (act_V a.1 (by simp [hp.ne_zero])) (x := dg 1 p) (by simpa using hp.pos), act_diag_act_diag_eq_self hp.pos]
  ring
lemma eig_conj (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) (h0 : f ≠ 0) {x : ℂ} (e : hecke κ χ f p = x • f) : x = χ p * conj x := by
  have := adj hp hN a a
  rw [e, peterssonInner_smul_left₂ _ a.1 a.1, peterssonInner_smul_right _ a.1 a.1, ← mul_assoc] at this
  exact mul_right_cancel₀ (fun h => h0 (eq_zero_of_ip_self_eq_zero₂ a.1 h)) this

end GeneralLinearForms.ClassicalNewforms.Hecke
