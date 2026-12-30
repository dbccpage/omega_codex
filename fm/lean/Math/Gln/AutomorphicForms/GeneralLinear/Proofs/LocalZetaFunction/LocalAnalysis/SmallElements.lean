import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmallElementsBit
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem unif {X : Type} [PseudoMetricSpace X] (Ψ : X → ℂ) (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ → Ψ x = Ψ y := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := tsupport Ψ) (c := fun z : X => Ψ ⁻¹' {Ψ z}) h2 (fun z => h1 _) (fun z _ => Set.mem_iUnion.2 ⟨z, rfl⟩)
  have key : ∀ x ∈ tsupport Ψ, ∀ y, dist y x < δ → Ψ y = Ψ x := fun x hx y hy => by
    obtain ⟨z, hz⟩ := H x hx
    have a1 : Ψ y = Ψ z := hz (Metric.mem_ball.2 hy)
    have a2 : Ψ x = Ψ z := hz (Metric.mem_ball_self hδ)
    rw [a1, a2]
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  by_cases hx : x ∈ tsupport Ψ
  · exact (key x hx y (by rwa [dist_comm])).symm
  · by_cases hy : y ∈ tsupport Ψ
    · exact key y hy x hxy
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]

theorem small {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < ε ∧ ‖t‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, ?_, ?_⟩
  · rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hlt.le (Nat.le_succ N)) hN
  · rw [norm_pow]; exact pow_lt_one₀ hp.le hlt (Nat.succ_ne_zero N)

theorem main : AdelicAnalysis.St_bas → GodementJacquet.AdicCompletionProperMeasure → St_bit := by
  intro hbas hlc k _ _ v n Ψ hΨ
  have B := hbas k
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  obtain ⟨δ, hδ, hu⟩ := unif Ψ hΨ.1 hΨ.2
  obtain ⟨R, hR⟩ := hΨ.2.isCompact.isBounded.subset_closedBall (0 : Mx n (v.adicCompletion k))
  set R' := max R 1 with hR'
  have hR1 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have out : ∀ x : Mx n (v.adicCompletion k), R' < ‖x‖ → Ψ x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    have := le_max_left R 1
    linarith
  obtain ⟨t, ht0, ht1, ht2⟩ := small B v (δ / R') (div_pos hδ hR1)
  refine ⟨t, ht0, ht2, fun t' ht' κ hκ x => ?_⟩
  have intK : ∀ κ ∈ KO v n, ∀ a b, ‖κ.val a b‖ ≤ 1 := fun κ hκ a b => by
    obtain ⟨κ₀, rfl⟩ := hκ
    exact (B.nrm v _).1.2 (κ₀.val a b).2
  have nle : ∀ (y : Mx n (v.adicCompletion k)) (c : ℝ), 0 ≤ c → (‖y‖ ≤ c ↔ ∀ a b, ‖y a b‖ ≤ c) := fun y c hc => by
    rw [pi_norm_le_iff_of_nonneg hc]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hc
  have mulB : ∀ (X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (c c' : ℝ), 0 ≤ c → 0 ≤ c' → (∀ a b, ‖X a b‖ ≤ c) → (∀ a b, ‖Y a b‖ ≤ c') → ∀ a b, ‖(X * Y) a b‖ ≤ c * c' := by
    intro X Y c c' hc hc' hX hY a b
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hc') fun i _ => by
      rw [norm_mul]; exact mul_le_mul (hX a i) (hY i b) (norm_nonneg _) hc
  have ent : ∀ (y : Mx n (v.adicCompletion k)) a b, ‖y a b‖ ≤ ‖y‖ := fun y a b => ((nle y ‖y‖ (norm_nonneg _)).1 le_rfl) a b
  have nL : ∀ κ ∈ KO v n, ∀ y : Mx n (v.adicCompletion k), ‖(of.symm (κ.val * of y) : Mx n (v.adicCompletion k))‖ ≤ ‖y‖ := fun κ hκ y =>
    (nle _ _ (norm_nonneg _)).2 fun a b => by simpa using mulB κ.val (of y) 1 ‖y‖ zero_le_one (norm_nonneg _) (intK κ hκ) (ent y) a b
  have nR : ∀ κ ∈ KO v n, ∀ y : Mx n (v.adicCompletion k), ‖(of.symm (of y * κ.val) : Mx n (v.adicCompletion k))‖ ≤ ‖y‖ := fun κ hκ y =>
    (nle _ _ (norm_nonneg _)).2 fun a b => by simpa using mulB (of y) κ.val ‖y‖ 1 (norm_nonneg _) zero_le_one (ent y) (intK κ hκ) a b
  have hκi := (KO v n).inv_mem hκ.1
  have hsm : ‖t'‖ * R' < δ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' hR1.le) ((lt_div_iff₀ hR1).1 ht1)
  by_cases hx : ‖x‖ ≤ R'
  · constructor
    · refine hu _ _ ?_
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((nle _ _ (mul_nonneg (norm_nonneg _) hR1.le)).2 fun a b => ?_) hsm
      have e : ((of.symm (κ.val * of x) : Mx n (v.adicCompletion k)) - x) a b = ((κ.val - 1) * of x) a b := by
        rw [sub_mul, one_mul]; rfl
      rw [e]
      exact mulB _ _ _ _ (norm_nonneg _) hR1.le hκ.2 (fun a b => le_trans (ent x a b) hx) a b
    · refine hu _ _ ?_
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((nle _ _ (mul_nonneg (norm_nonneg _) hR1.le)).2 fun a b => ?_) hsm
      have e : ((of.symm (of x * κ.val) : Mx n (v.adicCompletion k)) - x) a b = (of x * (κ.val - 1)) a b := by
        rw [mul_sub, mul_one]; rfl
      rw [e, mul_comm]
      exact mulB _ _ _ _ hR1.le (norm_nonneg _) (fun a b => le_trans (ent x a b) hx) hκ.2 a b
  · push_neg at hx
    have b1 : ‖x‖ ≤ ‖(of.symm (κ.val * of x) : Mx n (v.adicCompletion k))‖ := by
      have := nL κ⁻¹ hκi (of.symm (κ.val * of x))
      have e : (of.symm (κ⁻¹.val * of (of.symm (κ.val * of x))) : Mx n (v.adicCompletion k)) = x := by
        show of.symm (κ⁻¹.val * (κ.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      rwa [e] at this
    have b2 : ‖x‖ ≤ ‖(of.symm (of x * κ.val) : Mx n (v.adicCompletion k))‖ := by
      have := nR κ⁻¹ hκi (of.symm (of x * κ.val))
      have e : (of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) : Mx n (v.adicCompletion k)) = x := by
        show of.symm (of x * κ.val * κ⁻¹.val) = x
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      rwa [e] at this
    rw [out x hx, out _ (lt_of_lt_of_le hx b1), out _ (lt_of_lt_of_le hx b2)]
    exact ⟨rfl, rfl⟩

end GeneralLinearForms.Proofs₂.SmallElementsBit
