import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.EquivariantProjector

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K Module
section
variable {R S m : Type} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m] (x y z : ℤ) (D : (Fin 4 → m) → R)
def tensorSubIdSubTrace : (Fin 4 → m) → R := tensorOfMatrixMap (x • pr D - y • .id - z • (traceLinearMap m R R).smulRight 1)
def tensorSqSubSmul : (Fin 4 → m) → R := tensorOfMatrixMap (pr D ∘ₗ pr D - x • pr D)
theorem tensorSubIdSubTrace_apply (X) : pr (tensorSubIdSubTrace x y z D) X = x • pr D X - y • X - z • X.trace • 1 := by rw [tensorSubIdSubTrace, matrix_map_of_tensorOfMatrixMap]; rfl
theorem tensorSqSubSmul_apply (X) : pr (tensorSqSubSmul x D) X = pr D (pr D X) - x • pr D X := by rw [tensorSqSubSmul, matrix_map_of_tensorOfMatrixMap]; rfl
theorem tensor_eq_zero_iff_matrix_map_zero {D : (Fin 4 → m) → R} : D = 0 ↔ ∀ X, pr D X = 0 := ⟨fun h X => by simp [h], fun h => tensor_eq_of_matrix_map_eq (LinearMap.ext fun X => by simp [h])⟩
variable (φ : R →+* S)
theorem comp_tensorSubIdSubTrace : φ ∘ tensorSubIdSubTrace x y z D = tensorSubIdSubTrace x y z (φ ∘ D) := comp_tensorOfMatrixMap _ _ _ fun b => by
  change (x • pr D b - y • b - z • b.trace • 1 : Matrix m m R).map φ = x • pr (φ ∘ D) (b.map φ) - y • b.map φ - z • (b.map φ).trace • 1
  rw [← projector_map₂]; ext; simp [trace, one_apply, apply_ite φ, -zsmul_eq_mul]
theorem comp_tensorSqSubSmul : φ ∘ tensorSqSubSmul x D = tensorSqSubSmul x (φ ∘ D) := comp_tensorOfMatrixMap _ _ _ fun b => by
  change _ = pr (φ ∘ D) (pr (φ ∘ D) (b.map φ)) - x • pr (φ ∘ D) (b.map φ)
  rw [← projector_map₂, ← projector_map₂]; ext; simp [-zsmul_eq_mul]
end
theorem idempotent_transvection_commutant_trichotomy {k m : Type} [Field k] [CharZero k] [Fintype m] [DecidableEq m] (r3 : 3 ≤ Fintype.card m) {Ω : Matrix m m k} (o : Ωᵀ = -Ω) (d : Ω.det ≠ 0) {a b c : k} {D} (h : ∀ X, pr D X = a • X + (b * X.trace) • (1 : Matrix m m k) + c • (Ω⁻¹ * Xᵀ * Ω))
    (i2 : tensorSqSubSmul 1 D = 0) (i1 : pr D 1 = 1) : tensorSubIdSubTrace (Fintype.card m) 0 1 D = 0 ∨ tensorSubIdSubTrace 1 1 0 D = 0 ∨ ∃ x y z, ∃ l ≠ (0 : ℤ), tensorSqSubSmul l (tensorSubIdSubTrace x y z D ∘ swapMiddleSlots) = 0 ∧ fourTensorTrace (tensorSubIdSubTrace x y z D ∘ swapMiddleSlots) = l := by
  have u := d.isUnit
  have u1 := nonsing_inv_mul Ω u
  have u2 := mul_nonsing_inv Ω u
  have u3 : Ω⁻¹ᵀ = -Ω⁻¹ := by rw [transpose_nonsing_inv, o]; exact inv_eq_left_inv (by simp [u1])
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card m by omega)
  obtain ⟨t, e⟩ := not_forall.1 fun h => d (det_eq_zero_of_row_eq_zero i h)
  obtain ⟨j, -, n⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, t}) (t := .univ) (Finset.card_le_two.trans_lt r3)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
  have s1 : (single i j (1 : k)).trace = 0 := trace_single_eq_of_ne _ _ _ (Ne.symm n.1)
  have s2 : ∀ X : Matrix m m k, (Ω⁻¹ * Xᵀ * Ω).trace = X.trace ∧ Ω⁻¹ * (Ω⁻¹ * Xᵀ * Ω)ᵀ * Ω = X := fun X => ⟨by rw [trace_mul_cycle, u2, one_mul, trace_transpose], by
    simp only [transpose_mul, o, u3, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc, u1, one_mul]; rw [mul_assoc, u1, mul_one]⟩
  have q : (a * a + c * c - a) • single i j (1 : k) + (2 * a * c - c) • (Ω⁻¹ * (single i j 1)ᵀ * Ω) = 0 := by
    rw [← tensor_eq_zero_iff_matrix_map_zero.1 i2 (single i j 1), tensorSqSubSmul_apply, h (single i j 1), s1, mul_zero, zero_smul, add_zero, map_add, map_smul, map_smul, h, h, (s2 _).1, (s2 _).2, s1]; module
  have q1 : 2 * a * c - c = 0 := by
    have := congrArg (fun X => (Ω * X) j t) q
    simpa [mul_add, ← mul_assoc, u2, e, mul_single_apply_of_ne _ _ _ _ _ (Ne.symm n.2)] using this
  have q2 : a * a + c * c - a = 0 := by simpa [q1] using congrFun (congrFun q i) j
  have q3 : a + b * Fintype.card m + c = 1 := by simpa [u1] using congrFun (congrFun ((h 1).symm.trans i1) i) i
  have r0 : (Fintype.card m : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain rfl | c0 := eq_or_ne c 0
  · refine (mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination q2)).imp (fun o => tensor_eq_zero_iff_matrix_map_zero.2 fun X => ?_) fun o => .inl (tensor_eq_zero_iff_matrix_map_zero.2 fun X => ?_) <;> rw [tensorSubIdSubTrace_apply, h]
    · match_scalars <;> grind
    match_scalars <;> grind
  obtain ⟨s, s0, hs⟩ : ∃ s ≠ (0 : ℤ), 2 * c = s := (mul_self_eq_one_iff.1 (show 2 * c * (2 * c) = 1 by grind)).elim (⟨1, by simp, by simpa using ·⟩) (⟨-1, by simp, by simpa using ·⟩)
  have f : ∀ w, (tensorSubIdSubTrace (2 * Fintype.card m) (Fintype.card m) (1 - s) D ∘ swapMiddleSlots) w = Fintype.card m * s * (Ω⁻¹ (w 0) (w 1) * Ω (w 3) (w 2)) := fun w => by
    rw [Function.comp, swapMiddleSlots, ← projector_single (tensorSubIdSubTrace _ _ _ D), show pr _ _ = ((Fintype.card m : k) * s) • (Ω⁻¹ * (single (w 3) (w 1) 1)ᵀ * Ω) by rw [tensorSubIdSubTrace_apply, h]; match_scalars <;> grind]
    simp [mul_apply, single_apply, ite_and]
  have g : ∑ l, ∑ l', Ω l' l * Ω⁻¹ l' l = -Fintype.card m := (show _ = (Ωᵀ * Ω⁻¹).trace from rfl).trans (by simp [o, u2])
  have f' : ∀ X, pr (tensorSubIdSubTrace (2 * Fintype.card m) (Fintype.card m) (1 - s) D ∘ swapMiddleSlots) X = (Fintype.card m * s * ∑ l, ∑ l', Ω l' l * X l' l) • Ω⁻¹ := fun X => by
    rw [funext f]; ext; simp [pr, Finset.mul_sum, Finset.sum_mul]; ac_rfl
  refine .inr (.inr ⟨_, _, _, Fintype.card m * s * -Fintype.card m, by simp [s0]; omega, tensor_eq_zero_iff_matrix_map_zero.2 fun X => by rw [tensorSqSubSmul_apply, f' X, map_smul, f', g]; module, ?_⟩)
  push_cast
  rw [← g, Finset.sum_comm]
  rw [funext f, fourTensorTrace]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (mul_comm _ _)
theorem stableSubspaceTrichotomy_of_commutantOfTransvections (t3 : CommutantOfTransvections) : StableSubspaceTrichotomy := by
  rintro K m _ _ _ _ r3 G M ⟨k, _, _, O, ε, Ω, o, d, rd⟩ m1 nm nd
  obtain ⟨D, d1, d2, d3⟩ := exists_equivariant_projector_tensor G M nm nd
  obtain ⟨D, e, tx, -⟩ := rd D fun g n => (tensor_invariant_iff_conj_equivariant g D).2 (d3 g n)
  obtain rfl : O.subtype ∘ D = _ := e
  obtain ⟨a, b, c, h⟩ := t3 k m r3 Ω _ o d tx
  have ij : Function.Injective fun E : (Fin 4 → m) → O => O.subtype ∘ E := O.subtype_injective.comp_left
  have Z := fun (E : _ → O) (v : ε ∘ E = 0) h => let ⟨_, e, _, w⟩ := rd (O.subtype ∘ E) h; w (ij e ▸ v)
  have L : ∀ x y z, ∀ g ∈ G, tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ O.subtype ∘ tensorSubIdSubTrace x y z D) = O.subtype ∘ tensorSubIdSubTrace x y z D := fun x y z g n => (tensor_invariant_iff_conj_equivariant g _).2 fun X => by
    rw [comp_tensorSubIdSubTrace, tensorSubIdSubTrace_apply, tensorSubIdSubTrace_apply, map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, ← d3 g n, semilinearConj_apply g (_ • 1), show (X.trace • 1 : Matrix m m K).map g.1 = (X.map g.1).trace • 1 by ext; simp [trace, one_apply, apply_ite g.1],
      semilinearConj_apply g X, trace_mul_cycle]; simp
  have r0 : (Fintype.card m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have mo := fun {S : Type} [CommRing S] (φ : O →+* S) => Matrix.map_one (n := m) φ φ.map_zero φ.map_one
  refine (idempotent_transvection_commutant_trichotomy r3 o d h (by rw [← comp_tensorSqSubSmul, ij (a₂ := 0) ((comp_tensorSqSubSmul 1 D _).trans (tensor_eq_zero_iff_matrix_map_zero.2 fun X => by rw [tensorSqSubSmul_apply, one_smul]; exact sub_eq_zero.2 (d2 _ (d1 X))))]; exact funext fun _ => ε.map_zero)
    (by rw [← mo ε, ← projector_map₂, map_injective O.subtype_injective (a₂ := 1) ((projector_map₂ _ D 1).trans (d2 _ (mo O.subtype ▸ m1)))])).imp (fun v => ?_) (.imp (fun v => ?_) fun ⟨x, y, z, l, l0, v, w⟩ => ?_)
  · refine le_antisymm (fun X n => Submodule.mem_span_singleton.2 ⟨(Fintype.card m : K)⁻¹ * X.trace, ?_⟩) ((Submodule.span_singleton_le_iff_mem ..).2 m1)
    have := tensor_eq_zero_iff_matrix_map_zero.1 (Z _ ((comp_tensorSubIdSubTrace ..).trans v) (L _ _ _)) X
    rw [comp_tensorSubIdSubTrace, tensorSubIdSubTrace_apply, show pr _ X = X from d2 X n, zero_smul, sub_zero, one_smul, sub_eq_zero, natCast_zsmul, ← Nat.cast_smul_eq_nsmul K] at this
    rw [mul_smul, ← this, inv_smul_smul₀ r0]
  · refine eq_top_iff.2 fun X _ => ?_
    have := tensor_eq_zero_iff_matrix_map_zero.1 (Z _ ((comp_tensorSubIdSubTrace ..).trans v) (L _ _ _)) X
    rw [comp_tensorSubIdSubTrace, tensorSubIdSubTrace_apply, zero_smul, sub_zero, one_smul, one_smul, sub_eq_zero] at this
    exact this ▸ d1 X
  have e := fun g n => (tensor_invariant_iff_form_equivariant g _).1 (L x y z g n)
  rw [← comp_tensorSubIdSubTrace, Function.comp_assoc] at v w
  rw [Function.comp_assoc] at e
  generalize tensorSubIdSubTrace x y z D ∘ swapMiddleSlots = E at v w e
  have s := congrArg (· ∘ swapMiddleSlots) (Z (tensorSqSubSmul l E ∘ swapMiddleSlots) (congrArg (· ∘ swapMiddleSlots) ((comp_tensorSqSubSmul ..).trans v)) fun g n => (tensor_invariant_iff_form_equivariant g _).2 fun X => by
    rw [← Function.comp_assoc, comp_swapMiddleSlots_comp_swapMiddleSlots, comp_tensorSqSubSmul, tensorSqSubSmul_apply, tensorSqSubSmul_apply, e g n, e g n, actionOnBilinearForms, actionOnBilinearForms, actionOnBilinearForms, show ∀ A B : Matrix m m K, (A - l • B).map g.1 = A.map g.1 - l • B.map g.1 from fun A B => by ext; simp [-zsmul_eq_mul], mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc])
  simp only [← Function.comp_assoc _ _ swapMiddleSlots, comp_swapMiddleSlots_comp_swapMiddleSlots, comp_tensorSqSubSmul] at s
  have l1 : (l : K) ≠ 0 := Int.cast_ne_zero.2 l0
  have := (LinearMap.IsIdempotentElem.isProj_range ((l : K)⁻¹ • pr (O.subtype ∘ E)) (LinearMap.ext fun X => by
    simp only [End.mul_apply, LinearMap.smul_apply, map_smul, sub_eq_zero.1 ((tensorSqSubSmul_apply ..).symm.trans (tensor_eq_zero_iff_matrix_map_zero.1 s X)), ← Int.cast_smul_eq_zsmul K, inv_smul_smul₀ l1])).trace
  rw [map_smul, trace_matrix_map_eq_fourTensorTrace, ← map_fourTensorTrace, inv_smul_eq_iff₀ l1, LinearMap.range_smul _ _ (inv_ne_zero l1)] at this
  rw [← map_fourTensorTrace, O.subtype_injective (this.trans (show _ = O.subtype (l * (_ : ℕ)) from by rw [map_mul, map_intCast, map_natCast]; rfl)), map_mul, map_intCast, map_natCast, mul_eq_left₀ (Int.cast_ne_zero.2 l0), Nat.cast_eq_one, finrank_eq_one_iff'] at w
  obtain ⟨⟨_, X, rfl⟩, b0, w⟩ := w
  exact ⟨_, fun q => b0 (Subtype.ext q), fun g n => (w ⟨_, actionOnBilinearForms g X, rfl⟩).imp fun c q => (e g n X).symm.trans (congrArg Subtype.val q).symm⟩
end ProPGrothendieck.BigImage₂
