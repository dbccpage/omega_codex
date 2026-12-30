import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.UnipotentEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem diagonal_mul_comm₂ (hm : St_mat) (t t' : Fin n → (v.adicCompletion k)ˣ) : (dg t * dg t' : GL (Fin n) (v.adicCompletion k)) = dg t' * dg t := by
  rw [← ((hm _ n).dg).1, ← ((hm _ n).dg).1, mul_comm]

theorem singleEntryDiagonal_one (hm : St_mat) (i : ℕ) : (ai n i (1 : (v.adicCompletion k)ˣ) : GL (Fin n) (v.adicCompletion k)) = 1 := by
  have := singleEntryDiagonal_mul (n := n) hm i (1 : (v.adicCompletion k)ˣ) 1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem partC1 (hm : St_mat) (μ : Measure (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (z : ℂ)
    (t : Fin n → (v.adicCompletion k)ˣ) (htor : ∀ g, F (dg t * g) = z * F g) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) :
    ak v μ ϖ i F (dg t * g) j = z * ak v μ ϖ i F g j :=
  unitMean_eq_mul_unitMean μ F ϖ i g _ z j fun u _ => by
    rw [← mul_assoc, show ai n i (ϖ ^ j * u) * dg t = dg t * ai n i (ϖ ^ j * u) from diagonal_mul_comm₂ hm _ _, mul_assoc, htor]

theorem lim_zpow (hm : St_mat) (μ : Measure (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ)
    {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {F' : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : IsEventualValue P ρ (ak v μ ϖ i F) F') (e : ℤ) :
    ∀ g, F' (ai n i (ϖ ^ e) * g) = ρ ^ e * F' g := by
  have S1 : ∀ g, F' (ai n i ϖ * g) = ρ * F' g := fun g => sh hρ hL g _ fun j => unitMean_ai_mul_eq_succ hm μ F ϖ i g j
  induction e using Int.induction_on with
  | zero => intro g; simp [singleEntryDiagonal_one hm]
  | succ e ih =>
    intro g
    rw [_root_.zpow_add_one, mul_comm, singleEntryDiagonal_mul hm, mul_assoc, S1, ih, zpow_add_one₀ hρ]; ring
  | pred e ih =>
    intro g
    have h1 := S1 (ai n i (ϖ ^ (-(e : ℤ) - 1)) * g)
    rw [← mul_assoc, ← singleEntryDiagonal_mul hm, ← _root_.zpow_one_add, show (1 : ℤ) + (-(e : ℤ) - 1) = -(e : ℤ) by ring, ih] at h1
    rw [zpow_sub_one₀ hρ, mul_right_comm, h1]
    field_simp

theorem unramifiedCharacter_one (L : List ℂ) (j : ℕ) : chU v L j 1 = 1 := by simp [chU]

theorem unramifiedCharacter_eq_zpow (L : List ℂ) (j : ℕ) (τ : (v.adicCompletion k)ˣ) (e : ℤ) (h : ‖τ.val‖ = q v ^ (-e)) : chU v L j τ = L.getD j 1 ^ e := by
  have hq := GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  unfold chU
  have : -Real.log ‖τ.val‖ / Real.log (q v) = (e : ℝ) := by
    rw [h, Real.log_zpow]; push_cast; field_simp
  rw [this, Complex.ofReal_intCast, Complex.cpow_intCast]

theorem scal (ρ : ℂ) (x : ℝ) (e : ℤ) : (ρ * ((q v ^ x : ℝ) : ℂ)) ^ e * (((q v ^ (-e)) ^ x : ℝ) : ℂ) = ρ ^ e := by
  have hq : 0 < q v := lt_trans zero_lt_one (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v)
  have h1 : (q v ^ (-e)) ^ x = ((q v ^ x) ^ e)⁻¹ := by
    rw [_root_.zpow_neg, Real.inv_rpow (zpow_nonneg hq.le _), ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_comm]
  have h2 : ((q v ^ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hq x).ne'
  rw [h1, mul_zpow]; push_cast
  rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h2), mul_one]

theorem limitFunction_torus_equivariant (hb : St_bas) (hlc : AdicCompletionProperMeasure) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (F : GL (Fin n) (v.adicCompletion k) → ℂ)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (i : ℕ) (hi : i < n) (α : List ℂ) (hα : α.length = i)
    {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {F' : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : IsEventualValue P ρ (ak v μ ϖ i F) F')
    (htor : ∀ (t : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    (t : Fin n → (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) (ht : ∀ j, i + 1 ≤ j.val → t j = 1) :
    F' (dg t * g) = (∏ j : Fin n, chU v (α ++ [ρ * ((q v ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)]) j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F' g := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, ‖(t ⟨i, hi⟩).val‖ = q v ^ (-e) := by
    have d0 : Valued.v (t ⟨i, hi⟩).val ≠ 0 := (Valuation.ne_zero_iff _).2 (t ⟨i, hi⟩).ne_zero
    exact ⟨-WithZero.log (Valued.v (t ⟨i, hi⟩).val), (((hb k).nrm v _).2.1 _).1 (by rw [neg_neg, WithZero.exp_log d0])⟩
  have hq : 0 < q v := lt_trans zero_lt_one (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v)
  have hu : ‖((ϖ ^ (-e) * t ⟨i, hi⟩ : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = 1 := by
    rw [Units.val_mul, norm_mul, he, Units.val_zpow_eq_zpow_val, norm_zpow, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ, _root_.inv_zpow', neg_neg, ← zpow_add₀ hq.ne']
    simp
  have hdec : dg t = dg (fun j => if j.val < i then t j else 1) * (ai n i (ϖ ^ e) * ai n i (ϖ ^ (-e) * t ⟨i, hi⟩)) := by
    rw [← singleEntryDiagonal_mul hm, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
    unfold ai
    rw [← ((hm _ n).dg).1]
    congr 1
    funext j
    simp only [Pi.mul_apply]
    rcases lt_trichotomy j.val i with h | h | h
    · simp [h, h.ne]
    · have : j = ⟨i, hi⟩ := Fin.ext h
      subst this; simp
    · rw [ht j h]
      simp [h.ne', not_lt.2 h.le]
  have h0 := fun g' => htor (fun j => if j.val < i then t j else 1) g' fun j hj => by simp [not_lt.2 hj]
  rw [hdec, mul_assoc, mul_assoc, tr2 hρ hL _ _ _ ⟨0, fun j _ => partC1 hm μ F ϖ i _ _ h0 _ j⟩, lim_zpow hm μ F ϖ i hρ hL,
    tr2 hρ hL g _ 1 ⟨0, fun j _ => by rw [one_mul]; exact unitMean_unit_mul hlc hm μ F ϖ i _ hu g j⟩, one_mul, ← mul_assoc]
  congr 1
  have hr : ρ ^ e = ∏ j : Fin n, if j = ⟨i, hi⟩ then ρ ^ e else 1 := by simp
  rw [hr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j.val i with h | h | h
  · have hj : j ≠ ⟨i, hi⟩ := fun h' => h.ne (congrArg Fin.val h')
    simp only [h, if_true, hj, if_false, mul_one]
    congr 1
    unfold chU
    rw [List.getD_append _ _ _ _ (by rw [hα]; exact h)]
  · have : j = ⟨i, hi⟩ := Fin.ext h
    subst this
    simp only [lt_irrefl, if_false, if_true, unramifiedCharacter_one, Units.val_one, norm_one, Real.one_rpow, Complex.ofReal_one, mul_one, one_mul]
    rw [unramifiedCharacter_eq_zpow _ _ _ e he, he, List.getD_append_right _ _ _ _ (by rw [hα]), hα]
    simp only [Nat.sub_self, List.getD_cons_zero]
    exact (scal ρ _ e).symm
  · have hj : j ≠ ⟨i, hi⟩ := fun h' => h.ne' (congrArg Fin.val h')
    simp [ht j h, not_lt.2 h.le, hj, unramifiedCharacter_one]

end GeneralLinearForms.Proofs₂.GammaLimitFunction
