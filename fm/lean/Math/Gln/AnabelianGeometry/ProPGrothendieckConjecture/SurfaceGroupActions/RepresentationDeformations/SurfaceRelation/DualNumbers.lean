import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.SquareZeroExpansion

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix
section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]

theorem trace_mul_ad (Z x : Matrix n n A) (u : GL n A) : (Z * ad u x).trace = (ad u⁻¹ Z * x).trace := by
  simp only [ad, inv_inv]
  rw [← mul_assoc, trace_mul_comm]; simp only [mul_assoc]
theorem commute_of_trace_mul_ad_eq {Z : Matrix n n A} {u v : GL n A} (h : ∀ x, (Z * ad u x).trace = (Z * ad v x).trace) : Commute Z (v * u⁻¹).1 := by
  simp only [trace_mul_ad] at h
  have e : ad u⁻¹ Z = ad v⁻¹ Z := by
    ext k l
    simpa only [trace_mul_single, MulOpposite.op_one, one_smul] using h (single l k 1)
  have := congrArg (fun M => v.1 * M * (u⁻¹).1) e
  simp only [ad, inv_inv, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at this
  simpa only [Commute, SemiconjBy, Units.val_mul, mul_assoc] using this.symm
theorem ad_zero₂ (u : GL n A) : ad u 0 = 0 := by simp [ad]
theorem commute_of_trace_mul_commutatorDerivative_eq_zero {Z : Matrix n n A} {a b : GL n A} (h : ∀ p q, (Z * commutatorDerivative a b p q).trace = 0) : Commute Z a.1 ∧ Commute Z b.1 := by
  have h1 : Commute Z (a * b * a⁻¹ * 1⁻¹).1 := commute_of_trace_mul_ad_eq fun x => by
    have := h (x * a.1) 0
    simp only [commutatorDerivative, zero_mul, ad_zero₂, add_zero, sub_zero, Units.mul_inv_cancel_right, mul_sub, trace_sub] at this
    rw [adjoint_one_apply, sub_eq_zero.1 this]
  have h2 : Commute Z (a * b * a⁻¹ * b⁻¹ * a⁻¹).1 := commute_of_trace_mul_ad_eq fun x => by
    have := h 0 (x * b.1)
    simp only [commutatorDerivative, zero_mul, ad_zero₂, zero_add, sub_zero, Units.mul_inv_cancel_right, mul_sub, trace_sub] at this
    exact sub_eq_zero.1 this
  have ha : Commute Z a.1 := by
    have := (h1.units_inv_right.mul_right h2.units_inv_right).mul_right h1
    rwa [← Units.val_mul, ← Units.val_mul, show (a * b * a⁻¹ * 1⁻¹)⁻¹ * (a * b * a⁻¹ * b⁻¹ * a⁻¹)⁻¹ * (a * b * a⁻¹ * 1⁻¹) = a by group] at this
  refine ⟨ha, ?_⟩
  have := (ha.units_inv_right.mul_right h1).mul_right ha
  rwa [← Units.val_mul, ← Units.val_mul, show a⁻¹ * (a * b * a⁻¹ * 1⁻¹) * a = b by group] at this
theorem commute_vl_of_trace_mul_lr_eq_zero (Z : Matrix n n A) {g : ℕ} (α β : Fin g → GL n A) (h : ∀ ξ, (Z * RelationDerivative α β ξ).trace = 0) (i) : Commute Z (vl α β i) := by
  induction g with
  | zero => rcases i with i | i <;> exact i.elim0
  | succ g ih =>
    have key : ∀ p q ζ, (Z * (commutatorDerivative (α 0) (β 0) p q + ad (cm α β 0) (RelationDerivative (fun j => α j.succ) (fun j => β j.succ) ζ))).trace = 0 := fun p q ζ => by
      have := h (Sum.elim (Fin.cons p (ζ ∘ .inl)) (Fin.cons q (ζ ∘ .inr)))
      rwa [relationDerivative_succ, show (fun j => (Sum.elim (Fin.cons p (ζ ∘ .inl)) (Fin.cons q (ζ ∘ .inr)) : Fin (g + 1) ⊕ Fin (g + 1) → _)
        (Sum.map Fin.succ Fin.succ j)) = ζ from funext fun j => by cases j <;> rfl] at this
    obtain ⟨ha, hb⟩ := commute_of_trace_mul_commutatorDerivative_eq_zero (Z := Z) (a := α 0) (b := β 0) fun p q => by
      simpa only [(isLinearMap_relationDerivative _ _).map_zero, ad_zero₂, add_zero] using key p q 0
    have hc : Commute Z (cm α β 0).1 := ((ha.mul_right hb).mul_right ha.units_inv_right).mul_right hb.units_inv_right
    have t := ih (fun j => α j.succ) (fun j => β j.succ) fun ζ => by
      have := key 0 0 ζ
      simp only [commutatorDerivative, zero_mul, ad_zero₂, zero_add, sub_zero, trace_mul_ad] at this
      rwa [ad, inv_inv, mul_assoc _ Z, hc.eq, Units.inv_mul_cancel_left] at this
    rcases i with i | i <;> cases i using Fin.cases
    exacts [ha, t (.inl _), hb, t (.inr _)]
theorem exists_lr_eq_of_trace_eq_zero {g : ℕ} (α β : Fin g → GL n A) (hA : IsField A) (hs : ∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s)
    (W : Matrix n n A) (hW : W.trace = 0) : ∃ ξ, RelationDerivative α β ξ = W := by
  by_contra hn
  have hn' : W ∉ LinearMap.range ((isLinearMap_relationDerivative α β).mk' _) := hn
  have fr : Module.Free A (Matrix n n A ⧸ LinearMap.range ((isLinearMap_relationDerivative α β).mk' _)) :=
    @Module.Free.of_divisionRing A _ hA.toField.toDivisionRing _ (Submodule.Quotient.module (LinearMap.range ((isLinearMap_relationDerivative α β).mk' _)))
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn' inferInstance
  have e : ∀ M, φ M = (of (fun k l => φ (single l k 1)) * M).trace := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M, Finset.sum_comm]
    simp only [map_sum, trace, diag, mul_apply, of_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  obtain ⟨s, hZ⟩ := hs _ (commute_vl_of_trace_mul_lr_eq_zero (of fun k l => φ (single l k 1)) α β fun ξ => by
    rw [← e, ← Submodule.mem_bot A, ← h2]; exact Submodule.mem_map_of_mem ⟨ξ, rfl⟩)
  apply h1
  rw [e, hZ, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, hW, smul_zero]

omit [Fintype n] [DecidableEq n] in
theorem du_apply_eq_map_algebraMap_add_eps_smul {I : Type} (r D : I → Matrix n n A) (i : I) : du r D i = (r i).map (algebraMap A (DualNumber A)) +
    (DualNumber.eps : DualNumber A) • (D i).map (algebraMap A (DualNumber A)) := by
  ext k l <;> simp [du, TrivSqZeroExt.algebraMap_eq_inl] <;> rfl
theorem isUnit_du_apply {I : Type} (r D : I → Matrix n n A) (i : I) (h : IsUnit (r i)) : IsUnit (du r D i) := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  convert h using 1
  exact (TrivSqZeroExt.fstHom A A A).toRingHom.map_det _
theorem lr_eq_zero_iff_rel_dualNumber_eq_one {g : ℕ} (α β : Fin g → GL n A) (h : rel α β = 1) (ξ : Fin g ⊕ Fin g → Matrix n n A) :
    RelationDerivative α β ξ = 0 ↔ ∀ α' β' : Fin g → GL n (DualNumber A), (∀ i, (Sum.elim α' β' i).1 = du (vl α β) ξ i) → rel α' β' = 1 := by
  set f := algebraMap A (DualNumber A) with hf
  have key : ∀ α' β' : Fin g → GL n (DualNumber A), (∀ i, (Sum.elim α' β' i).1 = du (vl α β) ξ i) →
      (rel α' β').1 = 1 + (DualNumber.eps : DualNumber A) • (RelationDerivative α β ξ).map f := fun α' β' e => by
    have d : vl α' β' - vl (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) = (DualNumber.eps : DualNumber A) • fun i => (ξ i).map f :=
      funext fun i => by rw [Pi.sub_apply, generator_values_generalLinearMapOfRingHom, vl, e, du_apply_eq_map_algebraMap_add_eps_smul, add_sub_cancel_left]; rfl
    have := taylor_relation_eq_one_add_relationDerivative_mul (J := Ideal.span {(DualNumber.eps : DualNumber A)}) (by rw [Ideal.span_singleton_pow]; simp [sq])
      (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) α' β' fun i k l => by
        rw [← Pi.sub_apply (vl α' β'), d, pow_one]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rwa [d, (isLinearMap_relationDerivative _ _).map_smul, relationDerivative_generalLinearMapOfRingHom, linearisation_relationMap, h, map_one, Units.val_one, mul_one] at this
  refine ⟨fun z α' β' e => Units.ext (by rw [key _ _ e, z]; simp), fun z => ?_⟩
  have u : ∀ i, IsUnit (du (vl α β) ξ i) := fun i => isUnit_du_apply _ _ _ (Units.isUnit _)
  have e : ∀ i, (Sum.elim (fun j => (u (.inl j)).unit) (fun j => (u (.inr j)).unit) i).1 = du (vl α β) ξ i := fun i => by cases i <;> rfl
  have := key _ _ e
  rw [z _ _ e, Units.val_one, left_eq_add] at this
  ext k l
  simpa [hf, TrivSqZeroExt.algebraMap_eq_inl] using congrArg (fun M => (M k l).snd) this
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
