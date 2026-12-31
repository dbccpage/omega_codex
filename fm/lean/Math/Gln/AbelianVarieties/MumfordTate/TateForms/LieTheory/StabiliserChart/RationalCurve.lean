import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.TorusSemisimple

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section Chart

variable {J : Type} [Fintype J] [DecidableEq J]

def formSlotAction (s : J) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Module.End ℚ ((J → Fin n) → ℚ) where
  toFun R :=
    { toFun := fun w I => ∑ a, w (Function.update I s a) * R a (I s)
      map_add' := fun w w' => by
        funext I
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        funext I
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  map_add' R T := by
    refine LinearMap.ext fun w => funext fun I => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r R := by
    refine LinearMap.ext fun w => funext fun I => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

def formSlotwiseEval (w : (J → Fin n) → ℚ) (Rs : J → Matrix (Fin n) (Fin n) ℚ) (I : J → Fin n) : ℚ :=
  ∑ i : J → Fin n, w i * ∏ s, Rs s (i s) (I s)

theorem formSlotAction_apply (s : J) (R : Matrix (Fin n) (Fin n) ℚ) (w : (J → Fin n) → ℚ)
    (I : J → Fin n) : formSlotAction s R w I = ∑ a, w (Function.update I s a) * R a (I s) := rfl

theorem formSlotwiseEval_one (w : (J → Fin n) → ℚ) : formSlotwiseEval w (fun _ => 1) = w := by
  funext I
  unfold formSlotwiseEval
  rw [Finset.sum_eq_single I]
  · simp
  · intro i _ hi
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ I t := by
      by_contra hc
      push_neg at hc
      exact hi (funext hc)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht))
  · intro h
    exact absurd (Finset.mem_univ I) h

theorem formSlotwiseEval_formSlotAction (w : (J → Fin n) → ℚ) (Rs : J → Matrix (Fin n) (Fin n) ℚ) (s : J)
    (T : Matrix (Fin n) (Fin n) ℚ) :
    formSlotwiseEval (formSlotAction s T w) Rs = formSlotwiseEval w (Function.update Rs s (T * Rs s)) := by
  funext I
  have hsplit : ∀ (Q : J → Matrix (Fin n) (Fin n) ℚ) (i : J → Fin n),
      ∏ t, Q t (i t) (I t) = Q s (i s) (I s) * ∏ t ∈ Finset.univ.erase s, Q t (i t) (I t) :=
    fun Q i => (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
  have hrest : ∀ (i : J → Fin n) (a : Fin n),
      ∏ t ∈ Finset.univ.erase s, Rs t (Function.update i s a t) (I t)
        = ∏ t ∈ Finset.univ.erase s, Rs t (i t) (I t) :=
    fun i a => Finset.prod_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  have hrest' : ∀ (i : J → Fin n),
      ∏ t ∈ Finset.univ.erase s, Function.update Rs s (T * Rs s) t (i t) (I t)
        = ∏ t ∈ Finset.univ.erase s, Rs t (i t) (I t) :=
    fun i => Finset.prod_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  let e : (J → Fin n) × Fin n ≃ (J → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 s p.2, p.1 s)
      invFun := fun p => (Function.update p.1 s p.2, p.1 s)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hL : formSlotwiseEval (formSlotAction s T w) Rs I
      = ∑ p : (J → Fin n) × Fin n,
          w (Function.update p.1 s p.2) * T p.2 (p.1 s) * ∏ t, Rs t (p.1 t) (I t) := by
    rw [Fintype.sum_prod_type]
    simp only [formSlotwiseEval, formSlotAction_apply, Finset.sum_mul]
  have hR : formSlotwiseEval w (Function.update Rs s (T * Rs s)) I
      = ∑ p : (J → Fin n) × Fin n,
          w p.1 * (T (p.1 s) p.2 * Rs s p.2 (I s)) * ∏ t ∈ Finset.univ.erase s, Rs t (p.1 t) (I t) := by
    rw [Fintype.sum_prod_type]
    simp only [formSlotwiseEval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit, Function.update_self, hrest', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hR]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_self]
  rw [hsplit Rs p.1, hrest]
  ring

theorem formSlotAction_mul (s : J) (R T : Matrix (Fin n) (Fin n) ℚ) :
    formSlotAction s (R * T) = formSlotAction s T * formSlotAction s R := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [Module.End.mul_apply, formSlotAction_apply, Function.update_idem, Function.update_self,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem formSlotAction_one (s : J) : formSlotAction (n := n) s 1 = 1 := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp [formSlotAction_apply, Matrix.one_apply]

theorem formSlotAction_pow (s : J) (R : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    formSlotAction s (R ^ k) = formSlotAction s R ^ k := by
  induction k with
  | zero => simp [formSlotAction_one]
  | succ k ih => rw [pow_succ, formSlotAction_mul, ih, pow_succ']

theorem formSlotAction_commute {s t : J} (hst : s ≠ t) (R T : Matrix (Fin n) (Fin n) ℚ) :
    Commute (formSlotAction s R) (formSlotAction t T) := by
  show formSlotAction s R * formSlotAction t T = formSlotAction t T * formSlotAction s R
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [Module.End.mul_apply, formSlotAction_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.update_of_ne hst, Function.update_of_ne hst.symm, Function.update_comm hst]
  ring

theorem formSlotAction_isNilpotent {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z) (s : J) :
    IsNilpotent (formSlotAction s Z) := by
  obtain ⟨k, hk⟩ := hZ
  exact ⟨k, by rw [← formSlotAction_pow, hk, map_zero]⟩

theorem formSlotAction_exp {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z) (s : J) :
    formSlotAction s (IsNilpotent.exp Z) = IsNilpotent.exp (formSlotAction s Z) := by
  obtain ⟨k, hk⟩ := hZ
  have hk' : formSlotAction (J := J) s Z ^ k = 0 := by rw [← formSlotAction_pow, hk, map_zero]
  rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hk', map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, formSlotAction_pow]

theorem isNilpotent_sum_formSlotAction {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z)
    (T : Finset J) : IsNilpotent (∑ t ∈ T, formSlotAction t Z) := by
  refine Commute.isNilpotent_sum (fun t _ => formSlotAction_isNilpotent hZ t) fun s t _ _ => ?_
  by_cases h : s = t
  · subst h
    exact Commute.refl _
  · exact formSlotAction_commute h _ _

theorem formSlotwiseEval_ite_exp {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z)
    (T : Finset J) (w : (J → Fin n) → ℚ) :
    formSlotwiseEval w (fun t => if t ∈ T then IsNilpotent.exp Z else 1)
      = IsNilpotent.exp (∑ t ∈ T, formSlotAction t Z) w := by
  induction T using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.notMem_empty, if_false, Finset.sum_empty, IsNilpotent.exp_zero,
      Module.End.one_apply]
    exact formSlotwiseEval_one w
  | insert u T hu ih =>
    have hfun : (fun t => if t ∈ insert u T then IsNilpotent.exp Z else 1)
        = Function.update (fun t => if t ∈ T then IsNilpotent.exp Z else 1) u
            (IsNilpotent.exp Z * (fun t => if t ∈ T then IsNilpotent.exp Z else 1) u) := by
      funext t
      by_cases h : t = u
      · subst h
        simp [hu]
      · simp [h, Function.update_of_ne h]
    have hcomm : Commute (∑ t ∈ T, formSlotAction t Z) (formSlotAction u Z) :=
      Commute.sum_left _ _ _ fun t ht => formSlotAction_commute (fun h : t = u => hu (h ▸ ht)) _ _
    rw [hfun, ← formSlotwiseEval_formSlotAction, ih, formSlotAction_exp hZ, Finset.sum_insert hu, add_comm,
      IsNilpotent.exp_add_of_commute hcomm (isNilpotent_sum_formSlotAction hZ T)
        (formSlotAction_isNilpotent hZ u), Module.End.mul_apply]

theorem eval_nilpotent_exp_eq_exp_sum_formSlotAction {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z) (w : (J → Fin n) → ℚ) :
    ev w (IsNilpotent.exp Z) = IsNilpotent.exp (∑ t, formSlotAction t Z) w := by
  rw [← formSlotwiseEval_ite_exp hZ Finset.univ w]
  simp only [Finset.mem_univ, if_true]
  rfl

theorem sum_formSlotAction_apply_eq_derivation (Z : Matrix (Fin n) (Fin n) ℚ) (w : (J → Fin n) → ℚ) :
    (∑ t, formSlotAction t Z) w = der Z w := by
  funext I
  simp [formSlotAction_apply, der]

theorem eval_nilpotent_exp_eq_self_of_derivation_eq_zero {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z) {w : (J → Fin n) → ℚ}
    (hw : der Z w = 0) : ev w (IsNilpotent.exp Z) = w := by
  rw [eval_nilpotent_exp_eq_exp_sum_formSlotAction hZ]
  have h := IsNilpotent.exp_smul_eq_sum (k := 1) (m := w)
    (by rw [pow_one, Module.End.smul_def, sum_formSlotAction_apply_eq_derivation, hw]) (isNilpotent_sum_formSlotAction hZ Finset.univ)
  rw [← Module.End.smul_def, h]
  simp

theorem eval_nilpotent_exp_mem_of_derivation_mem {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : IsNilpotent Z)
    {W : Submodule ℚ ((J → Fin n) → ℚ)} (hW : ∀ w ∈ W, der Z w ∈ W) {w : (J → Fin n) → ℚ}
    (hw : w ∈ W) : ev w (IsNilpotent.exp Z) ∈ W := by
  rw [eval_nilpotent_exp_eq_exp_sum_formSlotAction hZ]
  obtain ⟨k, hk⟩ := isNilpotent_sum_formSlotAction (J := J) hZ Finset.univ
  have hpow : ∀ i, ((∑ t, formSlotAction t Z) ^ i) w ∈ W := by
    intro i
    induction i with
    | zero => simpa using hw
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, sum_formSlotAction_apply_eq_derivation]
      exact hW _ ih
  have h := IsNilpotent.exp_smul_eq_sum (k := k) (m := w)
    (by rw [hk, zero_smul]) (isNilpotent_sum_formSlotAction hZ Finset.univ)
  rw [← Module.End.smul_def, h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by
    rw [Module.End.smul_def]; exact hpow i)

theorem rat_form_eval_smul (r : ℚ) (w : (J → Fin n) → ℚ) (R : Matrix (Fin n) (Fin n) ℚ) :
    ev (r • w) R = r • ev w R := by
  funext I
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Chart

theorem coeff_truncated_matrix_exp (Z : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (N l : ℕ) (hl : l < N) :
    (Matrix.of fun i j =>
      ∑ m ∈ Finset.range N, Polynomial.monomial m (c ^ m / (m.factorial : ℚ) * (Z ^ m) i j)).map
        (·.coeff l) = (c ^ l / (l.factorial : ℚ)) • Z ^ l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hl)]

theorem exists_curve_nilpotent {Z : Matrix (Fin n) (Fin n) ℚ} (h : IsNilpotent Z) (c : ℚ) :
    ∃ P, IsCurve Z P 1 c := by
  obtain ⟨k, hk⟩ := h
  have hN : Z ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  let P : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Matrix.of fun i j =>
    ∑ m ∈ Finset.range (k + 2), Polynomial.monomial m (c ^ m / (m.factorial : ℚ) * (Z ^ m) i j)
  have hev : ∀ t : ℚ, P.map (Polynomial.eval t) = IsNilpotent.exp ((c * t) • Z) := by
    intro t
    have hN' : ((c * t) • Z) ^ (k + 2) = 0 := by rw [smul_pow, hN, smul_zero]
    rw [IsNilpotent.exp_eq_sum hN']
    ext i j
    simp only [P, Matrix.map_apply, Matrix.of_apply, Polynomial.eval_finset_sum,
      Polynomial.eval_monomial, Matrix.sum_apply, Matrix.smul_apply, smul_pow, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    field_simp
  have hnil : ∀ t : ℚ, IsNilpotent ((c * t) • Z) := fun t =>
    ⟨k, by rw [smul_pow, hk, smul_zero]⟩
  refine ⟨P, by simp, ?_, ?_, fun J _ _ => ⟨fun w hw t => ?_, fun W hW w hw t => ?_⟩⟩
  · rw [coeff_truncated_matrix_exp Z c (k + 2) 0 (by omega)]
    simp
  · rw [coeff_truncated_matrix_exp Z c (k + 2) 1 (by omega), Polynomial.coeff_one, if_neg one_ne_zero]
    simp
  · rw [hev, Polynomial.eval_one, one_pow, one_smul]
    refine eval_nilpotent_exp_eq_self_of_derivation_eq_zero (hnil t) ?_
    have : der ((c * t) • Z) w = (c * t) • der Z w := by
      funext I
      simp only [der, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hw, smul_zero]
  · rw [hev]
    refine eval_nilpotent_exp_mem_of_derivation_mem (hnil t) (fun v hv => ?_) hw
    have : der ((c * t) • Z) v = (c * t) • der Z v := by
      funext I
      simp only [der, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact W.smul_mem _ (hW v hv)

theorem isCurve_mul {X Y Z : Matrix (Fin n) (Fin n) ℚ} (hXYZ : X = Y + Z)
    (hJ : ∀ (J : Type) [Fintype J] [DecidableEq J],
        (∀ w : (J → Fin n) → ℚ, der X w = 0 → der Y w = 0 ∧ der Z w = 0) ∧
        ∀ W : Submodule ℚ ((J → Fin n) → ℚ), (∀ w ∈ W, der X w ∈ W) →
          ∀ w ∈ W, der Y w ∈ W ∧ der Z w ∈ W)
    {P₁ P₂ : Matrix (Fin n) (Fin n) (Polynomial ℚ)} {q : Polynomial ℚ} {c : ℚ}
    (h₁ : IsCurve Y P₁ q c) (h₂ : IsCurve Z P₂ 1 c) : IsCurve X (P₁ * P₂) q c := by
  obtain ⟨hq0, hA0, hA1, hA⟩ := h₁
  obtain ⟨-, hB0, hB1, hB⟩ := h₂
  have hc0 : ∀ M : Matrix (Fin n) (Fin n) (Polynomial ℚ),
      M.map (·.coeff 0) = M.map Polynomial.constantCoeff := fun M => by
    ext i j
    simp
  have hc1 : (P₁ * P₂).map (·.coeff 1)
      = P₁.map (·.coeff 1) * P₂.map (·.coeff 0) + P₁.map (·.coeff 0) * P₂.map (·.coeff 1) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
      Finset.sum_add_distrib]
    rw [add_comm]
  have hB1' : P₂.map (·.coeff 1) = c • Z := by
    rw [← hB1, Polynomial.coeff_one, if_neg one_ne_zero, zero_smul, sub_zero]
  have hev : ∀ t : ℚ, (P₁ * P₂).map (Polynomial.eval t)
      = P₁.map (Polynomial.eval t) * P₂.map (Polynomial.eval t) := by
    intro t
    rw [← Polynomial.coe_evalRingHom, Matrix.map_mul]
  refine ⟨hq0, ?_, ?_, fun J _ _ => ⟨fun w hw t => ?_, fun W hW w hw t => ?_⟩⟩
  · rw [hc0, Matrix.map_mul, ← hc0, ← hc0, hA0, hB0, mul_one]
  · rw [hc1, hA0, hB0, mul_one, one_mul, hB1', hXYZ, smul_add, ← hA1]
    abel
  · obtain ⟨hY, hZ⟩ := (hJ J).1 w hw
    rw [hev, ← ev_mul, (hA J).1 w hY t, rat_form_eval_smul, (hB J).1 w hZ t, Polynomial.eval_one,
      one_pow, one_smul]
  · have hWY : ∀ v ∈ W, der Y v ∈ W := fun v hv => ((hJ J).2 W hW v hv).1
    have hWZ : ∀ v ∈ W, der Z v ∈ W := fun v hv => ((hJ J).2 W hW v hv).2
    rw [hev, ← ev_mul]
    exact (hB J).2 W hWZ _ ((hA J).2 W hWY w hw t) t

theorem exists_curve (X : Matrix (Fin n) (Fin n) ℚ) : ∃ P q c, c ≠ 0 ∧ IsCurve X P q c := by
  obtain ⟨Y, Z, hXYZ, hZ, hY, hJ⟩ := jordan_der X
  obtain ⟨P₁, q, c, hc, h₁⟩ := exists_curve_semisimple hY
  obtain ⟨P₂, h₂⟩ := exists_curve_nilpotent hZ c
  exact ⟨P₁ * P₂, q, c, hc, isCurve_mul hXYZ hJ h₁ h₂⟩

end MumfordTateTateForms
