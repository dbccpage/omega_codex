import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.Reindexing
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

section shuffle
variable {A B C D' : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D']
  (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D')
  [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd]

theorem measurePreserving_shuffle_cd_ab : MeasurePreserving (fun q : A × ((B × C) × D') => ((q.2.1.2, q.2.2), (q.1, q.2.1.1)))
    (μa.prod ((μb.prod μc).prod μd)) ((μc.prod μd).prod (μa.prod μb)) := by
  have h1 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd)
  have h2 := (measurePreserving_prodAssoc μa μb (μc.prod μd)).symm MeasurableEquiv.prodAssoc
  have h3 := Measure.measurePreserving_swap (μ := μa.prod μb) (ν := μc.prod μd)
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext q; rfl

theorem measurePreserving_shuffle_a_cb_d : MeasurePreserving (fun q : (A × B) × (C × D') => (q.1.1, ((q.2.1, q.1.2), q.2.2)))
    ((μa.prod μb).prod (μc.prod μd)) (μa.prod ((μc.prod μb).prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id μa).prod ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod
    (MeasurePreserving.id μd))
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext q; rfl

end shuffle

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def shiftM {n r : ℕ} (h : 2 * r < n) (X : Matrix (Fin r) (Fin r) Q.x.K) (β : QL.Tri r → Q.x.K) :
    Fin r × Fin (n - r - 1) → Q.x.K := fun q =>
  if hq : n - 2 * r - 1 ≤ q.2.val then (X * QL.uT0 β) q.1 ⟨q.2.val - (n - 2 * r - 1), by have := q.2.isLt; omega⟩ else 0

def columnwiseInvMul {r L : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) (zz : Fin r × Fin L → Q.x.K) : Fin r × Fin L → Q.x.K :=
  fun q => ∑ k, a⁻¹ q.1 k * zz (k, q.2)

def oneSidedChangeOfVariables {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K)
    (s : (Fin r → Q.x.K) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))) :
    (QL.Tri r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K) :=
  (triInv r (lowerRightBlockCoords Q h s.2.1), outerCoordsOf Q h a X s.1 s.2.1 s.2.2)

theorem oneSidedChangeOfVariables_formula {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K)
    (s : (Fin r → Q.x.K) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))) :
    oneSidedChangeOfVariables Q h a X s = (triInv r (splitG (lastColumnsSplit n r h) s.2.1).2,
      fun q => Sum.elim (Sum.elim s.1 (columnwiseInvMul Q a s.2.2 + shiftM Q h X (splitG (lastColumnsSplit n r h) s.2.1).2))
        (splitG (lastColumnsSplit n r h) s.2.1).1 (outerIndexSplit n r h q)) := by
  rw [splitG_apply]
  refine Prod.ext rfl (funext fun q => ?_)
  simp only [oneSidedChangeOfVariables, outerCoordsOf]
  have h1 := Fin.lt_def.1 q.2.1
  have h2 := q.2.2.1
  have h3 := q.2.2.2.1
  have h4 := q.2.2.2.2
  by_cases hi : q.1.1.val < r
  · by_cases hj : q.1.2.val = r
    · simp only [outerIndexSplit, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Sum.elim_inl, show r < n - r by omega, lt_self_iff_false]
      rw [Matrix.add_apply, mul_Zm_apply_zero_col Q h _ _ _ _ (by simp), add_zero]
      simp [firstColumnMatrix₃]
    · simp only [outerIndexSplit, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
      have hb : (fun j => s.2.1 ((lastColumnsSplit n r h).symm (Sum.inr j))) = lowerRightBlockCoords Q h s.2.1 := rfl
      rw [hb, Pi.add_apply]
      by_cases hj2 : q.1.2.val < n - r
      · rw [dif_pos hj2, Matrix.add_apply]
        simp only [firstColumnMatrix₃, Matrix.of_apply, show q.1.2.val - r ≠ 0 by omega, if_false, zero_add, Matrix.mul_apply, MiddleColumnEntries,
          columnwiseInvMul, shiftM, show ¬ n - 2 * r - 1 ≤ q.1.2.val - r - 1 by omega, dif_neg, not_false_eq_true, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (show 1 ≤ q.1.2.val - r by omega)]
      · rw [dif_neg hj2, Matrix.add_apply, Ybr_eq]
        simp only [Matrix.mul_apply, LastColumnsBlock, Matrix.of_apply, columnwiseInvMul, shiftM,
          show n - 2 * r - 1 ≤ q.1.2.val - r - 1 by omega, dif_pos]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          first | rfl | (congr 2; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 2; exact Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega))) | (congr 1; exact congrArg _ (Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega)))) | (exact congrArg _ (Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega))))
        · refine Finset.sum_congr rfl fun k _ => ?_
          first | rfl | (congr 2; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 2; exact Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega))) | (congr 1; exact congrArg _ (Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega)))) | (exact congrArg _ (Prod.ext rfl (Fin.ext (by (try simp only [Fin.val_mk]); omega))))
  · simp only [outerIndexSplit, Equiv.coe_fn_mk, hi, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
    rfl

theorem shiftM_cont {n r : ℕ} (h : 2 * r < n) (X : Matrix (Fin r) (Fin r) Q.x.K) :
    Continuous fun β : QL.Tri r → Q.x.K => shiftM Q h X β := by
  refine continuous_pi fun q => ?_
  unfold shiftM
  split_ifs
  · exact ((continuous_const.matrix_mul (continuous_unitriangularMatrix (x := Q.x) r)).matrix_elem _ _)
  · exact continuous_const

theorem side_map {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K) (ha : IsUnit a.det) :
    Measurable (oneSidedChangeOfVariables Q h a X) ∧
    ((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))).map (oneSidedChangeOfVariables Q h a X) =
      ENNReal.ofReal (‖a.det‖ ^ (n - r - 1)) •
        ((Measure.pi fun _ : QL.Tri r => Q.D.dx).prod (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx)) := by
  have := Q.D.haar
  set c := ENNReal.ofReal (‖a.det‖ ^ (n - r - 1))
  let f1 := fun s : (Fin r → Q.x.K) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) =>
    (s.1, (s.2.1, columnwiseInvMul Q a s.2.2))
  let f2 := fun s : (Fin r → Q.x.K) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) =>
    (triInv r (splitG (lastColumnsSplit n r h) s.2.1).2,
      fun q => Sum.elim (Sum.elim s.1 (s.2.2 + shiftM Q h X (splitG (lastColumnsSplit n r h) s.2.1).2))
        (splitG (lastColumnsSplit n r h) s.2.1).1 (outerIndexSplit n r h q))
  have e : oneSidedChangeOfVariables Q h a X = f2 ∘ f1 := funext fun s => oneSidedChangeOfVariables_formula Q h a X s
  have hlin : Measurable (columnwiseInvMul Q (L := n - r - 1) a) := by
    unfold columnwiseInvMul; fun_prop
  have hf1m : Measurable f1 := measurable_fst.prodMk (measurable_snd.fst.prodMk (hlin.comp measurable_snd.snd))
  have hf1 : ((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
      (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))).map f1 =
      c • ((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))) := by
    have ef : f1 = Prod.map id (Prod.map id (columnwiseInvMul Q a)) := rfl
    rw [ef, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hlin), Measure.map_id,
      ← Measure.map_prod_map _ _ measurable_id hlin, Measure.map_id]
    have hl := lin_map Q.D (L := n - r - 1) a ha
    have el : columnwiseInvMul Q (L := n - r - 1) a = fun v q => ∑ k, a⁻¹ q.1 k * v (k, q.2) := rfl
    rw [el, hl, Measure.prod_smul_right, Measure.prod_smul_right]
  have g1 := (MeasurePreserving.id (Measure.pi fun _ : Fin r => Q.D.dx)).prod
    ((splitG_mp Q.D.dx (lastColumnsSplit n r h)).prod (MeasurePreserving.id (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)))
  have g2 := measurePreserving_shuffle_cd_ab (Measure.pi fun _ : Fin r => Q.D.dx) (Measure.pi fun _ : Fin (n - 2 * r) × Fin r => Q.D.dx)
    (Measure.pi fun _ : QL.Tri r => Q.D.dx) (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)
  have sk : MeasurePreserving (fun p : (QL.Tri r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K) =>
      (triInv r p.1, p.2 + shiftM Q h X p.1))
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) :=
    (triInv_mp Q.D r).skew_product (g := fun β w => w + shiftM Q h X β)
      ((continuous_snd.add ((shiftM_cont Q h X).comp continuous_fst)).measurable)
      (Filter.Eventually.of_forall fun β => map_add_right_eq_self _ _)
  have g3 := sk.prod (MeasurePreserving.id ((Measure.pi fun _ : Fin r => Q.D.dx).prod
    (Measure.pi fun _ : Fin (n - 2 * r) × Fin r => Q.D.dx)))
  have g4a := measurePreserving_shuffle_a_cb_d (Measure.pi fun _ : QL.Tri r => Q.D.dx) (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)
    (Measure.pi fun _ : Fin r => Q.D.dx) (Measure.pi fun _ : Fin (n - 2 * r) × Fin r => Q.D.dx)
  have J := ((splitG_mp Q.D.dx (outerIndexSplit n r h)).symm (splitG (outerIndexSplit n r h))).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ (Fin r × Fin (n - r - 1)) => Q.D.dx)).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin (n - 2 * r) × Fin r => Q.D.dx)))
  have g4 := ((MeasurePreserving.id (Measure.pi fun _ : QL.Tri r => Q.D.dx)).prod J).comp g4a
  have hf2 := g4.comp (g3.comp (g2.comp g1))
  have ef2 : f2 = (Prod.map id ((splitG (outerIndexSplit n r h)).symm ∘ Prod.map (MeasurableEquiv.sumPiEquivProdPi _).symm id) ∘
      (fun q => (q.1.1, ((q.2.1, q.1.2), q.2.2)))) ∘ (Prod.map (fun p => (triInv r p.1, p.2 + shiftM Q h X p.1)) id ∘
      ((fun q => ((q.2.1.2, q.2.2), (q.1, q.2.1.1))) ∘ Prod.map id (Prod.map (splitG (lastColumnsSplit n r h)) id))) := by
    funext s
    simp only [f2, Function.comp, Prod.map, id]
    refine Prod.ext rfl (funext fun q => ?_)
    rw [splitG_symm_apply]
    rfl
  rw [← ef2] at hf2
  refine ⟨e ▸ hf2.measurable.comp hf1m, ?_⟩
  rw [e, ← Measure.map_map hf2.measurable hf1m, hf1, Measure.map_smul (hf := hf2.measurable.aemeasurable), hf2.map_eq]

end ArtinGaloisProofs.SplitUnfolding
