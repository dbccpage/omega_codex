import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Clifford

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]

theorem cliffordBound_holds : CliffordBound k := by
  intro M _ _ n m f hn hm hf hadj hD
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos (dm k (WW (linearSystemDivisor k f))) with h0 | h0
  · have h1 := succ_le_dim_baseDivisor_of_linearIndependent f hf
    have h2 := deg_linearSystemDivisor (k := k) f
    have h3 := (riemannRochTheorem_holds k M (linearSystemDivisor k f)).2.2.1
    push_cast at hD
    omega
  · rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, gt_iff_lt, dim_riemannRoch_pos_iff] at h0
    obtain ⟨u, hu, hV⟩ := h0
    have hu' : u⁻¹ ≠ 0 := inv_ne_zero hu
    refine (ClosedSurfaceTowers.TowerLevelForms.cliffordRegularForms_holds k M (r + 1) (fun i => f i / u⁻¹) hm ?_ (fun i => Or.inr fun V => ?_) ?_ ?_).1.le
    · have := hf.map' (LinearMap.mulRight k u) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hu))
      simp only [div_inv_eq_mul]
      exact this
    · have a1 := hV V
      have a2 := iInf_ord_le_ord V f i
      rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder, baseDivisor_apply_eq_neg_iInf_ord] at a1
      rw [div_inv_eq_mul, ordw_mul_eq_ord_add_ordw V (hf.ne_zero i) hu, ordw_eq_ord_add_ordw_one V hu]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · simpa only [div_div_div_cancel_right₀ hu'] using hadj
    · rw [sysDeg_div_eq f hf.ne_zero hu']
      exact hD

theorem cliffordBound_example_line : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (n m : ℕ) (f : Fin m → M), IsFunctionFieldOfGenus k M n ∧ 2 ≤ m ∧
    LinearIndependent k f ∧ adjoin k {z : M | ∃ i j, z = f i / f j} = ⊤ ∧ FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 ≤ 2 * m := by
  have ht := RatFunc.transcendental_X (K := k)
  have ha : k⟮(RatFunc.X : RatFunc k)⟯ = ⊤ := RatFunc.adjoin_X
  refine ⟨RatFunc k, _, _, _, 2, ![1, RatFunc.X], ⟨_, inferInstance, inferInstance, rfl⟩, le_rfl, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro c hc
    rw [← Algebra.algebraMap_eq_smul_one] at hc
    exact ht (hc ▸ isAlgebraic_algebraMap c)
  · rw [eq_top_iff, ← ha]
    refine adjoin.mono _ _ _ ?_
    rintro z rfl
    exact ⟨1, 0, by simp⟩
  · have h1 := (poleDivisorDegree_holds k (RatFunc k) _ ht).2
    rw [ha, IntermediateField.finrank_top] at h1
    have h2 : sysDeg k ![1, (RatFunc.X : RatFunc k)] = 1 := by
      rw [sysDeg, ← finsum_neg_distrib]
      refine (finsum_congr fun V => ?_).trans h1.symm
      rw [iInf_ord_eq_of_le_of_exists_eq V ![1, (RatFunc.X : RatFunc k)] (n := min 0 (ord V RatFunc.X))]
      · omega
      · intro i
        fin_cases i <;> simp [ord_one]
      · rcases le_total 0 (ord V (RatFunc.X : RatFunc k)) with h | h
        · exact ⟨0, by simp [ord_one, h]⟩
        · exact ⟨1, by simp [h]⟩
    rw [h2]
    norm_num

end ProPGrothendieck
