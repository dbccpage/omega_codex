import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem eq_zero_of_weighted_power_sums_eq_zero {C Q : Type} [Field C] [CharZero C] [Fintype Q] (b y : Q → C) (h : ∀ q q', b q = b q' → y q = y q')
    (h0 : ∀ k < Fintype.card Q, ∑ q, b q ^ k * y q = 0) (q0 : Q) : y q0 = 0 := by
  set T := Finset.univ.filter fun q => b q ≠ b q0 with hT
  set P : C[X] := ∏ q ∈ T, (X - Polynomial.C (b q)) with hP
  have hd : P.natDegree < Fintype.card Q := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card]
    exact Finset.card_lt_univ_of_notMem (x := q0) (by simp [hT])
  have h1 : ∑ q, P.eval (b q) * y q = 0 := by
    have : ∀ q, P.eval (b q) = ∑ k ∈ Finset.range (Fintype.card Q), P.coeff k * b q ^ k := fun q => eval_eq_sum_range' hd _
    simp_rw [this, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h0 k (Finset.mem_range.1 hk), mul_zero]
  have h2 : ∀ q, P.eval (b q) * y q = if b q = b q0 then P.eval (b q0) * y q0 else 0 := by
    intro q
    split_ifs with hq
    · rw [hq, h q q0 hq]
    · rw [hP, eval_prod, Finset.prod_eq_zero (i := q) (by simp [hT, hq]) (by simp), zero_mul]
  rw [Finset.sum_congr rfl fun q _ => h2 q, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : P.eval (b q0) ≠ 0 := by
    rw [hP, eval_prod, Finset.prod_ne_zero_iff]
    intro q hq
    simp only [hT, Finset.mem_filter] at hq
    simpa [sub_eq_zero] using hq.2.symm
  have h4 : (Finset.univ.filter fun q => b q = b q0).card ≠ 0 := Finset.card_ne_zero.2 ⟨q0, by simp⟩
  simpa [h3, h4] using h1

theorem exists_right_coset_representatives {G : Type} [Group G] (H : Subgroup G) : ∃ s : G ⧸ H → G, (∀ g, ∃ q, ∃ h ∈ H, g = h * s q) ∧
    ∀ g, ∃ π : Equiv.Perm (G ⧸ H), ∀ q, ∃ h ∈ H, s q * g = h * s (π q) := by
  have key : ∀ g : G, ∃ h ∈ H, g = h * ((g⁻¹ : G) : G ⧸ H).out⁻¹ := fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    exact ⟨h, h.2, by rw [hh]; group⟩
  refine ⟨fun q => q.out⁻¹, fun g => ⟨_, key g⟩, fun g => ⟨MulAction.toPerm g⁻¹, fun q => ?_⟩⟩
  obtain ⟨h, hh, e⟩ := key (q.out⁻¹ * g)
  refine ⟨h, hh, e.trans ?_⟩
  congr 3
  rw [mul_inv_rev, inv_inv, ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  rfl

theorem exists_integral_forms_unit_at_primitive_vectors {C : Type} [NormedField C] [IsUltrametricDist C] (ι Q : Type) [Fintype ι] [Fintype Q]
    (hz : ∀ M : ℕ, ∃ z : Fin M → C, (∀ a, ‖z a‖ ≤ 1) ∧ ∀ a b, a ≠ b → ‖z a - z b‖ = 1) :
    ∃ (M : ℕ) (α : Fin M → ι → C), (∀ a i, ‖α a i‖ ≤ 1) ∧ ∀ u : Q → ι → C, (∀ q i, ‖u q i‖ ≤ 1) → (∀ q, ∃ i, 1 ≤ ‖u q i‖) →
      ∃ a, ∀ q, 1 ≤ ‖∑ i, α a i * u q i‖ := by
  set D := Fintype.card ι
  obtain ⟨z, hz1, hz2⟩ := hz (Fintype.card Q * D + 1)
  let e := Fintype.equivFin ι
  refine ⟨_, fun a i => z a ^ (e i : ℕ), fun a i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 a), fun u hu hu1 => ?_⟩
  let V := (NormedField.valuation (K := C)).valuationSubring
  have hV : ∀ x : C, ‖x‖ ≤ 1 → x ∈ V := fun x hx => by
    rw [Valuation.mem_valuationSubring_iff]; exact_mod_cast hx
  let r := IsLocalRing.residue V
  have hr : ∀ x : V, r x = 0 ↔ ‖(x : C)‖ < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]; exact_mod_cast Iff.rfl
  let P : Q → (IsLocalRing.ResidueField V)[X] := fun q => ∑ i, monomial (e i) (r ⟨u q i, hV _ (hu q i)⟩)
  have hP0 : ∀ q, P q ≠ 0 := fun q h => by
    obtain ⟨i, hi⟩ := hu1 q
    have := congrArg (fun f => coeff f (e i)) h
    simp only [P, finsetSum_coeff, coeff_monomial, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, coeff_zero, hr] at this
    exact absurd hi (not_le.2 this)
  have hPd : ∀ q, (P q).natDegree ≤ D := fun q =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (e i).2.le
  have hd : (∏ q, P q).natDegree < Fintype.card (Fin (Fintype.card Q * D + 1)) := by
    rw [Fintype.card_fin]
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => hPd q
  have hi : Function.Injective fun a => r ⟨z a, hV _ (hz1 a)⟩ := fun a b hab => by
    by_contra hne
    have := (hr (⟨z a, hV _ (hz1 a)⟩ - ⟨z b, hV _ (hz1 b)⟩)).1 (by rw [map_sub, sub_eq_zero]; exact hab)
    simp [hz2 a b hne] at this
  by_contra hc
  push Not at hc
  refine Finset.prod_ne_zero_iff.2 (fun q _ => hP0 q) (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun a => ?_) hd)
  obtain ⟨q, hq⟩ := hc a
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  have := (hr (∑ i, ⟨z a, hV _ (hz1 a)⟩ ^ (e i : ℕ) * ⟨u q i, hV _ (hu q i)⟩)).2 (by simpa using hq)
  rw [map_sum] at this
  simp only [map_mul, map_pow] at this
  simpa only [P, eval_finsetSum, eval_monomial, mul_comm] using this
end ProPGrothendieck.SurfaceActionLimitTower.A
