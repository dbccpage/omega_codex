import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.MeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem newX_inv {R r a : ℕ} (c c' : Fin a → Q.x.K) (hc : ∀ i, c i + c' i = 0) (X : Fin R × Fin r → Q.x.K) :
    newX Q c (newX Q c' X) = X := by
  funext p
  simp only [newX]
  by_cases hp : p.2.val = a
  · rw [if_pos hp, if_pos hp]
    have e : (∑ k : Fin r, if h : k.val < a then (X (p.1, k) + (if k.val = a then
        ∑ k' : Fin r, (if h' : k'.val < a then X (p.1, k') * c' ⟨k'.val, h'⟩ else 0) else 0)) * c ⟨k.val, h⟩ else 0) =
        ∑ k : Fin r, if h : k.val < a then X (p.1, k) * c ⟨k.val, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < a
      · rw [dif_pos hk, dif_pos hk, if_neg (by omega), add_zero]
      · rw [dif_neg hk, dif_neg hk]
    rw [e, add_assoc, ← Finset.sum_add_distrib]
    have : ∀ k : Fin r, ((if h : k.val < a then X (p.1, k) * c' ⟨k.val, h⟩ else 0) +
        (if h : k.val < a then X (p.1, k) * c ⟨k.val, h⟩ else 0)) = 0 := by
      intro k
      by_cases hk : k.val < a
      · rw [dif_pos hk, dif_pos hk]; linear_combination X (p.1, k) * hc ⟨k.val, hk⟩
      · rw [dif_neg hk, dif_neg hk, add_zero]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_const_zero, add_zero]
  · rw [if_neg hp, if_neg hp, add_zero, add_zero]

theorem movedUpperCoords_inv {n r j : ℕ} (v w : Fin r → Q.x.K) (hvw : ∀ i, v i + w i = 0) (yd : QL.TYd n r j → Q.x.K)
    (X : Fin (j - r) × Fin r → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    movedUpperCoords Q n r j v (movedUpperCoords Q n r j w yd X yk) X yk = yd := by
  funext p
  simp only [movedUpperCoords]
  by_cases h : p.1.1.val < j - r
  · rw [dif_pos h, dif_pos h]
    have e : xv Q X v ⟨p.1.1.val, h⟩ + xv Q X w ⟨p.1.1.val, h⟩ = 0 := by
      simp only [xv, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_eq_zero fun m _ => by rw [hvw m, mul_zero]
    linear_combination (-sectionRowEntry Q n r j yk p.1.2) * e
  · simp only [dif_neg h, zero_mul, sub_zero]

theorem zC_zC_eq_self_of_add_eq_zero {r m a : ℕ} (c c' : Fin a → Q.x.K) (hc : ∀ i, c i + c' i = 0) (z : Fin r × Fin m → Q.x.K) :
    zC Q c (zC Q c' z) = z := by
  funext p
  simp only [zC]
  by_cases hp : p.1.val < a ∧ a < r
  · rw [dif_pos hp, dif_pos hp, dif_neg (fun h => lt_irrefl a h.1)]
    linear_combination (-z (⟨a, hp.2⟩, p.2)) * hc ⟨p.1.val, hp.1⟩
  · rw [dif_neg hp, dif_neg hp, sub_zero, sub_zero]

def InverseColumnMoveMap (n r j a : ℕ) (c : Fin a → Q.x.K) (q : MixedParameterSpace Q n r j) : MixedParameterSpace Q n r j :=
  (newX Q (fun i => -c i) q.1, (movedUpperCoords Q n r j (fun i => -cHat Q r c i) q.2.1 q.1 q.2.2.1.1,
    ((q.2.2.1.1, zC Q (fun i => -c i) (fun t => q.2.2.1.2 t - columnRowProduct Q n r j (cHat Q r c) q.2.2.1.1 t)),
     (q.2.2.2.1, fun t => q.2.2.2.2 t - columnRowProduct Q n r j (cHat Q r c) q.2.2.2.1 t))))

theorem S_T {n r j a : ℕ} (c : Fin a → Q.x.K) (q : MixedParameterSpace Q n r j) : ColumnMoveMap Q n r j a c (InverseColumnMoveMap Q n r j a c q) = q := by
  have hX : newX Q c (newX Q (fun i => -c i) q.1) = q.1 := newX_inv Q _ _ (fun i => by ring) _
  unfold ColumnMoveMap InverseColumnMoveMap
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)))
  · exact hX
  · dsimp only
    rw [hX]; exact movedUpperCoords_inv Q _ _ (fun i => by ring) _ _ _
  · dsimp only
    rw [zC_zC_eq_self_of_add_eq_zero Q _ _ (fun i => by ring)]; funext t; ring
  · dsimp only
    funext t; ring

theorem T_S {n r j a : ℕ} (c : Fin a → Q.x.K) (q : MixedParameterSpace Q n r j) : InverseColumnMoveMap Q n r j a c (ColumnMoveMap Q n r j a c q) = q := by
  unfold ColumnMoveMap InverseColumnMoveMap
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)))
  · exact newX_inv Q (fun i => -c i) c (fun i => by ring) q.1
  · dsimp only
    exact movedUpperCoords_inv Q (fun i => -cHat Q r c i) (cHat Q r c) (fun i => by ring) _ _ _
  · dsimp only
    have e : (fun t => (columnRowProduct Q n r j (cHat Q r c) q.2.2.1.1 t + zC Q c q.2.2.1.2 t) -
      columnRowProduct Q n r j (cHat Q r c) q.2.2.1.1 t) = zC Q c q.2.2.1.2 := by funext t; ring
    rw [e]; exact zC_zC_eq_self_of_add_eq_zero Q (fun i => -c i) c (fun i => by ring) _
  · dsimp only
    funext t; ring

section Eqv
variable {n r j a : ℕ}

theorem meas_S (c : Fin a → Q.x.K) : Measurable (ColumnMoveMap Q n r j a c) := by
  refine Measurable.prodMk ((cont_newX Q c).measurable.comp measurable_fst) (Measurable.prodMk ?_
    (Measurable.prodMk (Measurable.prodMk measurable_snd.snd.fst.fst ?_) (Measurable.prodMk measurable_snd.snd.snd.fst ?_)))
  · exact (cont_movedUpperCoords Q _).measurable.comp (measurable_snd.fst.prodMk
      (((cont_newX Q c).measurable.comp measurable_fst).prodMk measurable_snd.snd.fst.fst))
  · exact (Continuous.measurable (continuous_pi fun t => ((continuous_apply t).comp ((continuous_zrow Q (cHat Q r c)).comp continuous_fst)).add
      ((continuous_apply t).comp ((continuous_columnMatrix_mul Q c).comp continuous_snd)))).comp (measurable_snd.snd.fst)
  · have hz : Continuous (fun p : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
        fun t => columnRowProduct Q n r j (cHat Q r c) p.1 t + p.2 t) :=
      continuous_pi fun t => ((continuous_apply t).comp ((continuous_zrow Q (cHat Q r c)).comp continuous_fst)).add
        ((continuous_apply t).comp continuous_snd)
    exact hz.measurable.comp (measurable_snd.snd.snd)

theorem meas_T (c : Fin a → Q.x.K) : Measurable (InverseColumnMoveMap Q n r j a c) := by
  refine Measurable.prodMk ((cont_newX Q _).measurable.comp measurable_fst) (Measurable.prodMk ?_
    (Measurable.prodMk (Measurable.prodMk measurable_snd.snd.fst.fst ?_) (Measurable.prodMk measurable_snd.snd.snd.fst ?_)))
  · exact (cont_movedUpperCoords Q _).measurable.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.fst.fst))
  · have hz : Continuous (fun p : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
        zC Q (fun i => -c i) (fun t => p.2 t - columnRowProduct Q n r j (cHat Q r c) p.1 t)) :=
      (continuous_columnMatrix_mul Q (fun i => -c i)).comp (continuous_pi fun t => ((continuous_apply t).comp continuous_snd).sub
        ((continuous_apply t).comp ((continuous_zrow Q (cHat Q r c)).comp continuous_fst)))
    exact hz.measurable.comp (measurable_snd.snd.fst)
  · have hz : Continuous (fun p : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
        fun t => p.2 t - columnRowProduct Q n r j (cHat Q r c) p.1 t) :=
      continuous_pi fun t => ((continuous_apply t).comp continuous_snd).sub
        ((continuous_apply t).comp ((continuous_zrow Q (cHat Q r c)).comp continuous_fst))
    exact hz.measurable.comp (measurable_snd.snd.snd)

def ColumnMoveEquiv (n r j a : ℕ) (c : Fin a → Q.x.K) : MixedParameterSpace Q n r j ≃ᵐ MixedParameterSpace Q n r j where
  toFun := ColumnMoveMap Q n r j a c
  invFun := InverseColumnMoveMap Q n r j a c
  left_inv := T_S Q c
  right_inv := S_T Q c
  measurable_toFun := meas_S Q c
  measurable_invFun := meas_T Q c

theorem columnMoveEquiv_apply (c : Fin a → Q.x.K) (q : MixedParameterSpace Q n r j) : ColumnMoveEquiv Q n r j a c q = ColumnMoveMap Q n r j a c q := rfl

theorem mpT (c : Fin a → Q.x.K) : MeasurePreserving (InverseColumnMoveMap Q n r j a c) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) :=
  (mpS Q c).symm (ColumnMoveEquiv Q n r j a c)
end Eqv
end ArtinGaloisProofs.ColumnMove
