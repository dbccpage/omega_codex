import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PoleDivisor

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem divisor_deg_finset_sum {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : CoordinatisedFunctionField k) {J : Type} (s : Finset J) (D : J → Dv k M.F) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (∑ j ∈ s, D j) = ∑ j ∈ s, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (D j) := by
  induction s using Finset.induction_on with
  | empty => simp [deg_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, deg_add, ih]
theorem ulr_of_nrm : FunctionAndNormValues₂ → ULr := by
  intro hN k _ _ _ d n
  refine ⟨(d + 1) * n.toNat + 2, fun M hM a ha => ?_⟩
  set N := (d + 1) * n.toNat + 2 with hNd
  set D : Dv k M.F := ∑ j, M.pv (a j) + (N : ℤ) • M.pv M.x with hD
  have hdeg : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D ≤ (d + 1) * n.toNat + N * d := by
    rw [hD, deg_add, divisor_deg_finset_sum, deg_smul, ← M.poleDegree_eq_deg_poleDivisor, M.poleDegree_x hN]
    refine add_le_add ?_ (by exact_mod_cast Nat.mul_le_mul_left N hM)
    calc _ ≤ ∑ _j : Fin (d + 1), (n.toNat : ℤ) := Finset.sum_le_sum fun j _ => by rw [← M.poleDegree_eq_deg_poleDivisor]; exact (ha j).trans (Int.self_le_toNat n)
      _ = _ := by simp
  have hD0 : 0 ≤ D := add_nonneg (Finset.sum_nonneg fun j _ => M.poleDivisor_pv_nonneg _) (zsmul_nonneg (M.poleDivisor_pv_nonneg _) (Int.natCast_nonneg N))
  have hd0 : 0 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by rw [← deg_zero (k := k) (F := M.F)]; exact deg_mono hD0
  have hmem : ∀ t : Fin (d + 1) × Fin N, M.x ^ (t.2 : ℕ) * a t.1 ∈ RiemannRochSubspace₄ D := by
    rintro ⟨j, l⟩
    rw [mem_riemannRochSpace_iff₆]
    by_cases h : M.x ^ (l : ℕ) * a j = 0
    · exact Or.inl h
    refine Or.inr fun P => ?_
    rw [ord_mul P (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), ord_pow, hD, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finset_sum_apply, smul_eq_mul]
    have h1 : M.pv (a j) P ≤ ∑ j, M.pv (a j) P := Finset.single_le_sum (f := fun j => M.pv (a j) P) (fun j _ => M.poleDivisor_pv_nonneg _ P) (Finset.mem_univ j)
    have h2 : -ord P (a j) ≤ M.pv (a j) P := by rw [M.pv_apply_eq_max_neg_ord]; omega
    have h3 : -ord P M.x ≤ M.pv M.x P := by rw [M.pv_apply_eq_max_neg_ord]; omega
    have h4 : 0 ≤ M.pv M.x P := M.poleDivisor_pv_nonneg _ P
    have h5 : ((l : ℕ) : ℤ) ≤ N := by exact_mod_cast l.2.le
    have h6 : (0 : ℤ) ≤ (l : ℕ) := Int.natCast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 h6, mul_le_mul_of_nonneg_right h5 h4]
  have := riemannRochSpace_finiteDimensional D
  have hni : ¬ LinearIndependent k fun t : Fin (d + 1) × Fin N => (⟨_, hmem t⟩ : RiemannRochSubspace₄ D) := fun h => by
    have h1 := h.fintype_card_le_finrank
    have h2 := dim_riemannRoch_le_deg_add_one (D := D) (by omega)
    rw [dim_eq_finrank_riemannRochSpace] at h2
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have h3 : (((d + 1) * N : ℕ) : ℤ) ≤ _ := (Int.ofNat_le.2 h1).trans (h2.trans (add_le_add_left hdeg 1))
    have h4 : (N : ℤ) = (d + 1) * n.toNat + 2 := by rw [hNd]; push_cast; rfl
    push_cast at h3
    nlinarith
  obtain ⟨g, hg, t, ht⟩ := Fintype.not_linearIndependent_iff.1 hni
  refine ⟨fun j l => g (j, l), fun h => ht (congrFun (congrFun h t.1) t.2), ?_⟩
  have := congrArg Subtype.val hg
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Fintype.sum_prod_type] at this
  simpa only [Algebra.smul_def, mul_assoc] using this
end ProPGrothendieck.NodalCurveReduction
