import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceIndicator₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet
open scoped Topology

section iw
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def mm : Ideal (v.adicCompletionIntegers k) where
  carrier := {y | Valued.v (y : v.adicCompletion k) < 1}
  add_mem' := fun {a b} ha hb => by
    show Valued.v ((a : v.adicCompletion k) + b) < 1
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by
    show Valued.v ((0 : v.adicCompletion k)) < 1
    rw [map_zero]; exact zero_lt_one
  smul_mem' := fun c y hy => by
    show Valued.v ((c : v.adicCompletion k) * y) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hy

end iw

theorem valued_det_le_one_of_mem_maximalCompact₂ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := hx
  have : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x₀).val.det = (v.adicCompletionIntegers k).subtype x₀.val.det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact x₀.val.det.2
theorem valued_det_eq_one_of_mem_maximalCompact₃ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det = 1 := by
  have h1 := valued_det_le_one_of_mem_maximalCompact₂ v x hx
  have h2 := valued_det_le_one_of_mem_maximalCompact₂ v x⁻¹ ((KO v n).inv_mem hx)
  have h3 : Valued.v x.val.det * Valued.v x⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v x.val.det * Valued.v x⁻¹.val.det := h3.symm
    _ ≤ Valued.v x.val.det * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem exists_mem_congruenceSubgroup_val_eq {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) {n : ℕ} (t : v.adicCompletion k) (ht : ‖t‖ < 1) (x : Matrix (Fin n) (Fin n) (v.adicCompletion k))
    (hx : ∀ a b, ‖(x - 1) a b‖ ≤ ‖t‖) : ∃ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = x := by
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((B.nrm v x).2.2 y).2
  have lt1 : ∀ z : v.adicCompletion k, ‖z‖ < 1 → Valued.v z < 1 := fun z hz => by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 z).1).2 (by rwa [map_one])
    rw [norm_one] at this; linarith
  have int : ∀ a b, x a b ∈ v.adicCompletionIntegers k := fun a b => by
    rw [← (B.nrm v _).1]
    have e : x a b = (x - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [e]
    refine le_trans (um _ _) (max_le (le_trans (hx a b) ht.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  set x₀ : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := fun a b => ⟨x a b, int a b⟩ with hx₀
  have hmap : x₀.map (Ideal.Quotient.mk (mm v)) = 1 := by
    ext a b
    rw [Matrix.map_apply, Matrix.one_apply]
    have h1 : x₀ a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b ∈ mm v := by
      show Valued.v ((x₀ a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b : v.adicCompletionIntegers k) : v.adicCompletion k) < 1
      have e : ((x₀ a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b : v.adicCompletionIntegers k) : v.adicCompletion k) = (x - 1) a b := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp [hx₀]
      rw [e]; exact lt1 _ (lt_of_le_of_lt (hx a b) ht)
    have h2 := (Ideal.Quotient.eq).2 h1
    rw [h2, Matrix.one_apply]; split_ifs <;> simp
  have hdet : x₀.det - 1 ∈ mm v := by
    rw [← Ideal.Quotient.eq, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  have hv1 : Valued.v ((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) = 1 := by
    have h1 : Valued.v (((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) - 1) < 1 := hdet
    have e : ((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) = (((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) - 1) + 1 := by ring
    have h2 := (Valued.v : Valuation (v.adicCompletion k) _).map_add_eq_of_lt_right (x := ((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) - 1) (y := 1) (by rwa [map_one])
    rw [← e, map_one] at h2
    exact h2
  have hu : IsUnit x₀.det := by
    have hne : ((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine isUnit_iff_exists_inv.2 ⟨⟨((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · have h : Valued.v (((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k)⁻¹) ≤ 1 := by rw [map_inv₀, hv1, inv_one]
      exact h
    · show ((x₀.det : v.adicCompletionIntegers k) : v.adicCompletion k) * _ = 1
      exact mul_inv_cancel₀ hne
  have hu' : IsUnit x₀ := (Matrix.isUnit_iff_isUnit_det _).2 hu
  have hval : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype hu'.unit).val = x := by
    ext a b; rfl
  exact ⟨GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype hu'.unit, ⟨⟨hu'.unit, rfl⟩, fun a b => by rw [hval]; exact hx a b⟩, hval⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → CongruenceIndicatorIsTestFunction := by
  intro hbas hcmp _ hlc _ _ _ k _ _ v n μ _ t ht ht1
  have B := hbas k
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((B.nrm v x).2.2 y).2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  set A : Set (Mx n (v.adicCompletion k)) := {x | ‖x - of.symm 1‖ ≤ ‖t‖} with hA
  have memA : ∀ x : Mx n (v.adicCompletion k), x ∈ A ↔ ∀ a b, ‖(of x - 1) a b‖ ≤ ‖t‖ := fun x => by
    show ‖x - of.symm 1‖ ≤ ‖t‖ ↔ _
    rw [pi_norm_le_iff_of_nonneg hn.le]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hn.le
  have hAo : IsOpen A := by
    have : A = ⋂ a, ⋂ b, (fun x : Mx n (v.adicCompletion k) => (of x - 1) a b) ⁻¹' Metric.closedBall 0 ‖t‖ := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; exact memA x
    rw [this]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => (IsUltrametricDist.isOpen_closedBall _ hn.ne').preimage ?_
    show Continuous fun x : Mx n (v.adicCompletion k) => x a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (continuous_apply_apply a b).sub continuous_const
  have hAk : IsCompact A := by
    have : A = Metric.closedBall (of.symm 1) ‖t‖ := by ext x; rw [Metric.mem_closedBall, dist_eq_norm]; rfl
    rw [this]; exact isCompact_closedBall _ _
  have hAc : IsOpen Aᶜ := hAk.isClosed.isOpen_compl
  have mulB : ∀ (X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (c c' : ℝ), 0 ≤ c → 0 ≤ c' → (∀ a b, ‖X a b‖ ≤ c) → (∀ a b, ‖Y a b‖ ≤ c') → ∀ a b, ‖(X * Y) a b‖ ≤ c * c' := by
    intro X Y c c' hc hc' hX hY a b
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hc') fun i _ => by
      rw [norm_mul]; exact mul_le_mul (hX a i) (hY i b) (norm_nonneg _) hc
  have intK : ∀ κ ∈ KO v n, ∀ a b, ‖κ.val a b‖ ≤ 1 := fun κ hκ a b => (((hcmp k n).ko v κ).1 hκ a b).1
  have stL : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x ∈ A, of.symm (κ.val * of x) ∈ A := fun κ hκ x hx => (memA _).2 fun a b => by
    have e : of (of.symm (κ.val * of x)) - 1 = κ.val * (of x - 1) + (κ.val - 1) := by
      show κ.val * of x - 1 = _
      rw [mul_sub, mul_one]; abel
    rw [e, Matrix.add_apply]
    refine le_trans (um _ _) (max_le ?_ (hκ.2 a b))
    simpa using mulB κ.val (of x - 1) 1 ‖t‖ zero_le_one hn.le (intK κ hκ.1) ((memA x).1 hx) a b
  have stR : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x ∈ A, of.symm (of x * κ.val) ∈ A := fun κ hκ x hx => (memA _).2 fun a b => by
    have e : of (of.symm (of x * κ.val)) - 1 = (of x - 1) * κ.val + (κ.val - 1) := by
      show of x * κ.val - 1 = _
      rw [sub_mul, one_mul]; abel
    rw [e, Matrix.add_apply]
    refine le_trans (um _ _) (max_le ?_ (hκ.2 a b))
    simpa using mulB (of x - 1) κ.val ‖t‖ 1 hn.le zero_le_one ((memA x).1 hx) (intK κ hκ.1) a b
  have invK : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := fun κ hκ => ⟨(KO v n).inv_mem hκ.1, fun a b => by
    have e : κ⁻¹.val - 1 = -(κ⁻¹.val * (κ.val - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel]; simp
    rw [e, Matrix.neg_apply, norm_neg]
    simpa using mulB κ⁻¹.val (κ.val - 1) 1 ‖t‖ zero_le_one hn.le (intK κ⁻¹ ((KO v n).inv_mem hκ.1)) hκ.2 a b⟩
  have hP : (fun x : Mx n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) = fun x => if x ∈ A then (1 : ℂ) else 0 := rfl
  rw [hP]
  refine ⟨⟨fun s => ?_, HasCompactSupport.intro hAk fun x hx => by simp only [if_neg hx]⟩, fun κ hκ x => ?_, ?_⟩
  · by_cases h1 : (1 : ℂ) ∈ s <;> by_cases h0 : (0 : ℂ) ∈ s
    · convert isOpen_univ
      ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
    · convert hAo
      ext x; simp only [Set.mem_preimage]; split_ifs with h <;> simp [h, h1, h0]
    · convert hAc
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff]; split_ifs with h <;> simp [h, h1, h0]
    · convert isOpen_empty
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; split_ifs <;> assumption
  · have iffL : of.symm (κ.val * of x) ∈ A ↔ x ∈ A := ⟨fun h => by
      have := stL κ⁻¹ (invK κ hκ) _ h
      have e : of.symm (κ⁻¹.val * of (of.symm (κ.val * of x))) = x := by
        show of.symm (κ⁻¹.val * (κ.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      rwa [e] at this, stL κ hκ x⟩
    have iffR : of.symm (of x * κ.val) ∈ A ↔ x ∈ A := ⟨fun h => by
      have := stR κ⁻¹ (invK κ hκ) _ h
      have e : of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) = x := by
        show of.symm (of x * κ.val * κ⁻¹.val) = x
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      rwa [e] at this, stR κ hκ x⟩
    exact ⟨by simp only [iffL], by simp only [iffR]⟩
  · have h1A : (of.symm 1 : Mx n (v.adicCompletion k)) ∈ A := by simp [hA]
    haveI s1 : SigmaFinite μ := inferInstance
    haveI s2 : (Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
    haveI s3 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
    have hpos : 0 < (muM μ n n) A := by
      unfold muM; exact hAo.measure_pos _ ⟨_, h1A⟩
    have hfin : (muM μ n n) A < ⊤ := by
      unfold muM; exact hAk.measure_lt_top
    refine ⟨((muM μ n n) A).toReal, ENNReal.toReal_pos hpos.ne' hfin.ne, fun H _ j Φ hΦ e g => ?_⟩
    have hint : (fun x => ex0 (fun y => Φ (g * j y)) x * restrictToDetValuation e (fun x : Mx n (v.adicCompletion k) => if x ∈ A then (1 : ℂ) else 0) x) = A.indicator fun _ => if e = 0 then Φ g else 0 := by
      funext x
      by_cases hx : x ∈ A
      · obtain ⟨κ, hκ, hv⟩ := exists_mem_congruenceSubgroup_val_eq B v t ht1 (of x) ((memA x).1 hx)
        have hu : IsUnit (of x) := hv ▸ κ.isUnit
        have e1 : ex0 (fun y => Φ (g * j y)) x = Φ g := by
          simp only [ex0, dif_pos hu]
          have : hu.unit = κ := Units.ext hv.symm
          rw [this]; exact hΦ κ hκ g
        have e2 : Valued.v (of x).det = 1 := by rw [← hv]; exact valued_det_eq_one_of_mem_maximalCompact₃ v κ hκ.1
        rw [Set.indicator_of_mem hx, e1]
        simp only [restrictToDetValuation, e2, if_pos hx]
        by_cases he : e = 0
        · subst he; simp
        · rw [if_neg he, if_neg (fun h => he (by
            have := WithZero.exp_eq_one.1 h.symm
            omega)), mul_zero]
      · rw [Set.indicator_of_notMem hx]
        simp only [restrictToDetValuation, if_neg hx]; split_ifs <;> simp
    unfold LocalMatrixIntegral
    rw [hint, integral_indicator_const _ hAk.isClosed.measurableSet]
    split_ifs
    · simp [Measure.real, Complex.real_smul]
    · simp

end GeneralLinearForms.Proofs₂.CongruenceIndicator₂
