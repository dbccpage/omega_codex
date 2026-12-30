import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.System

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
open MvPowerSeries ProP.Comparison ProP.Comparison.Model

variable {σ κ Q : Type} {g : ℕ} [CommRing Q] {R : Subring Q}

theorem hasCoeffsIn_pderiv {f : MvPowerSeries σ Q} (hf : HasCoeffsIn R f) (k : σ) :
    HasCoeffsIn R (pderiv k f) := fun d => by
  rw [coeff_pderiv]
  exact mul_mem (hf _) (add_mem (natCast_mem R _) R.one_mem)

theorem hasSubst_axis : HasSubst (Sum.elim X 0 : Fin g ⊕ Fin g → MvPowerSeries (Fin g) Q) :=
  hasSubst_of_constantCoeff_zero (by simp)

def onAxis : MvPowerSeries (Fin g ⊕ Fin g) Q →ₐ[Q] MvPowerSeries (Fin g) Q := substAlgHom hasSubst_axis

theorem onAxis_along (a b : ℤ) (f : MvPowerSeries (Fin g) Q) :
    onAxis (along a b f) = rescale (fun _ => (a : Q)) f := by
  rw [along_apply, onAxis, substAlgHom_subst (hasSubst_line a b), rescale_eq_subst]
  congr 1
  funext i
  simp only [line, map_add, map_mul, algHom_C, substAlgHom_X]
  simp [smul_eq_C_mul]

theorem onAxis_along_one (b : ℤ) (f : MvPowerSeries (Fin g) Q) : onAxis (along 1 b f) = f := by
  rw [onAxis_along, Int.cast_one, ← Pi.one_def, rescale_one, RingHom.id_apply]

theorem onAxis_along_zero (b : ℤ) (f : MvPowerSeries (Fin g) Q) :
    onAxis (along 0 b f) = C (constantCoeff f) := by
  rw [onAxis_along, Int.cast_zero, ← Pi.zero_def, rescale_zero_apply]

section tangent
variable {x : Fin g → MvPowerSeries (Fin g) Q} (T : IsTangent x) {F : MvPowerSeries (Fin g ⊕ Fin g) Q}

theorem onAxis_expandPair (F) : onAxis (T.expandPair F) = T.expand (onAxis F) := by
  conv_lhs => rw [T.expandPair_apply, onAxis, substAlgHom_subst T.hasSubst_pair_inverse, ← onAxis]
  conv_rhs =>
    rw [onAxis, substAlgHom_apply, IsTangent.expand, substAlgHom_subst hasSubst_axis, ← IsTangent.expand]
  congr 1
  funext i
  cases i <;>
    simp [pair, onAxis_along_one, onAxis_along_zero, T.expand_X, T.isTangent_inverse.constantCoeff_eq]

theorem hasCoeffsIn_expand_onAxis (hF : HasCoeffsIn R (T.expandPair F)) (k : Fin g) :
    HasCoeffsIn R (T.expand (onAxis (pderiv (.inr k) F))) := by
  have e : onAxis (pderiv (.inr k) (T.expandPair F)) = T.expand (onAxis (pderiv (.inr k) F)) := by
    rw [T.expandPair_apply, pderiv_subst T.constantCoeff_pair_inverse]
    simp only [← T.expandPair_apply]
    simp [pair, pderiv_inr_along, onAxis_along_zero, constantCoeff_pderiv, T.isTangent_inverse.coeff_eq,
      onAxis_expandPair]
  rw [← e, onAxis, substAlgHom_apply]
  exact hasCoeffsIn_subst hasSubst_axis (Sum.rec hasCoeffsIn_X fun _ => (coeffsIn _ R).zero_mem)
    (hasCoeffsIn_pderiv hF _)

theorem hasCoeffsIn_pderiv_expand (add : ∀ a, HasCoeffsIn R (T.operation 1 1 a)) {f}
    (hf : ∀ k, HasCoeffsIn R (T.expand (pderiv k f))) (a) : HasCoeffsIn R (pderiv a (T.expand f)) := by
  have mem {h} (H : HasCoeffsIn R h) : h ∈ regular R (Subtype.val : coeffsIn (Fin g) R → _) :=
    polynomials_le_regular (self_mem_polynomials (⟨h, H⟩ : coeffsIn (Fin g) R))
  refine hasCoeffsIn_of_mem_regular (fun h : coeffsIn (Fin g) R => h.2)
    (mem_regular_of_linear (v := fun a => pderiv a (T.expand f)) (M := fun a k => T.expand (pderiv k (x a)))
      (fun a k => mem ?_) (fun a k => ?_) (fun k => T.expand_pderiv f k ▸ mem (hf k)) a)
  · simpa [pderiv_inr_along, onAxis_along_one] using hasCoeffsIn_expand_onAxis T (add a) k
  · rw [T.constantCoeff_expand, constantCoeff_pderiv, T.coeff_eq]

theorem hasCoeffsIn_inverse (hx : ∀ i, HasCoeffsIn R (x i)) (i) : HasCoeffsIn R (T.inverse i) := by
  obtain ⟨y, rfl⟩ : ∃ y : Fin g → MvPowerSeries (Fin g) R, x = fun i => map R.subtype (y i) :=
    ⟨fun i d => ⟨_, hx i d⟩, rfl⟩
  have U : IsTangent y := ⟨fun i => Subtype.ext (T.constantCoeff_eq i),
    fun i j => Subtype.ext ((T.coeff_eq i j).trans (by split_ifs <;> rfl))⟩
  rw [show T.inverse i = map R.subtype (U.inverse i) from T.bijective.1 (by
    rw [T.subst_inverse, ← map_subst U.hasSubst, U.subst_inverse, map_X])]
  exact fun d => (coeff d (U.inverse i)).2

end tangent

variable [Fintype κ] [Algebra ℚ Q] {S : ThetaSystem Q κ g} (N : S.IsNormalised)

structure AdditionIsOver (R : Subring Q) : Prop where
  add : ∀ a, HasCoeffsIn R (N.law.add a)
  sub : ∀ a, HasCoeffsIn R (N.law.sub a)
  parallelogram : HasCoeffsIn R N.law.parallelogram
  zeta : ∀ k, HasCoeffsIn R
    (N.isTangent.expandPair (along 1 1 (S.zeta k) - along 1 0 (S.zeta k) - along 0 1 (S.zeta k)))

theorem additionIsOver_of_form (h : ∀ j, HasCoeffsIn R (S.form j)) : AdditionIsOver N R := by
  have inv : HasCoeffsIn R S.inv := hasCoeffsIn_of_mul
    (by rw [mul_comm, N.form_mul_inv]; exact (coeffsIn _ R).one_mem) (h none) N.constantCoeff_form
  have parameter (a) : HasCoeffsIn R (S.parameter a) := (coeffsIn _ R).mul_mem (h _) inv
  have zeta (k) : HasCoeffsIn R (S.zeta k) := (coeffsIn _ R).mul_mem (hasCoeffsIn_pderiv (h _) k) inv
  have m {a b f} (hf : HasCoeffsIn R f) : along a b f ∈ coeffsIn (Fin g ⊕ Fin g) R := hasCoeffsIn_along a b hf
  have key {F} (hF : F ∈ coeffsIn _ R) : HasCoeffsIn R (N.isTangent.expandPair F) := by
    rw [IsTangent.expandPair_apply]
    refine hasCoeffsIn_subst N.isTangent.hasSubst_pair_inverse (fun i => ?_) hF
    cases i <;> exact m (hasCoeffsIn_inverse _ parameter _)
  exact ⟨fun a => key (m (parameter a)), fun a => key (m (parameter a)),
    key (mul_mem (mul_mem (m (h _)) (m (h _))) (pow_mem (mul_mem (m inv) (m inv)) 2)),
    fun k => key (sub_mem (sub_mem (m (zeta k)) (m (zeta k))) (m (zeta k)))⟩

variable {N}

theorem AdditionIsOver.inf {R' : Subring Q} (H : AdditionIsOver N R) (H' : AdditionIsOver N R') :
    AdditionIsOver N (R ⊓ R') :=
  ⟨fun a d => ⟨H.add a d, H'.add a d⟩, fun a d => ⟨H.sub a d, H'.sub a d⟩,
    fun d => ⟨H.parallelogram d, H'.parallelogram d⟩, fun k d => ⟨H.zeta k d, H'.zeta k d⟩⟩

theorem AdditionIsOver.isOver (H : AdditionIsOver N R)
    (hessian : ∀ k k', constantCoeff (pderiv k (pderiv k' (S.form none))) = 0) : N.law.IsOver R where
  constantCoeff_add := N.isTangent.constantCoeff_operation _ _
  constantCoeff_sub := N.isTangent.constantCoeff_operation _ _
  constantCoeff_quasiLog := N.forall_quasiLog (P := (constantCoeff · = 0))
    (by simp [IsTangent.constantCoeff_expand])
    (by simp [IsTangent.constantCoeff_expand, ThetaSystem.zeta, N.deriv])
  constantCoeff_logTheta :=
    (N.isTangent.constantCoeff_expand _).trans (constantCoeff_logSeries N.constantCoeff_form)
  constantCoeff_parallelogram := (N.isTangent.constantCoeff_expandPair _).trans N.constantCoeff_parallelogram
  coeff_log := N.isTangent.isTangent_inverse.coeff_eq
  log_add i := by simp [ThetaSystem.IsNormalised.law, IsTangent.subst_operation_inverse]
  log_sub i := by simp [ThetaSystem.IsNormalised.law, IsTangent.subst_operation_inverse, sub_eq_add_neg]
  pderiv_logTheta j := by simp only [ThetaSystem.IsNormalised.law, IsTangent.pderiv_expand, N.pderiv_log_form]
  logTheta_add := by
    have e : N.isTangent.expandPair (logSeries S.parallelogram) =
        (PowerSeries.log Q).subst (N.isTangent.expandPair S.parallelogram - 1) := by
      simp only [IsTangent.expandPair_apply]
      exact subst_logSeries N.isTangent.hasSubst_pair_inverse N.constantCoeff_parallelogram
    simpa only [ThetaSystem.IsNormalised.law, IsTangent.subst_operation, two_mul, map_add, e,
      IsTangent.expandPair_left, IsTangent.expandPair_right] using
      congrArg N.isTangent.expandPair N.log_parallelogram
  add_mem := H.add
  sub_mem := H.sub
  parallelogram_mem := H.parallelogram
  pderiv_mem := by
    refine N.forall_quasiLog (P := fun f => ∀ a, HasCoeffsIn R (pderiv a f)) ?_ ?_ <;>
      refine fun j => hasCoeffsIn_pderiv_expand _ H.add fun k => ?_
    · change _ ∈ coeffsIn _ R
      obtain rfl | h := eq_or_ne j k <;> simp [*]
    · have h0 : constantCoeff (pderiv k (S.zeta j)) = 0 := by simp [ThetaSystem.zeta, hessian, N.deriv]
      simpa [pderiv_inr_along, onAxis_along_one, onAxis_along_zero, h0] using
        hasCoeffsIn_expand_onAxis _ (H.zeta j) k
  coboundary_mem := by
    refine N.forall_quasiLog (P := fun f => N.law.coboundary f ∈ coeffsIn _ R) ?_ ?_ <;> intro k <;>
      rw [N.coboundary_expand]
    · simp [along_X, line]
    · exact H.zeta k

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
