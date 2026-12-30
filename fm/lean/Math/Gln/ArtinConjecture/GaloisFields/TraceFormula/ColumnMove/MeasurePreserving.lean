import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.PointwiseIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section Gen
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem measurePreserving_skewProduct_snd (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (g : α → β → β)
    (hg : Measurable (Function.uncurry g)) (h : ∀ x, MeasurePreserving (g x) ν ν) :
    MeasurePreserving (fun p : α × β => (p.1, g p.1 p.2)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product hg (Filter.Eventually.of_forall fun x => (h x).map_eq)

theorem measurePreserving_shear_fst [AddGroup β] [MeasurableAdd₂ β] (μ : Measure β) (ν : Measure γ) [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] (g : γ → β) (hg : Measurable g) :
    MeasurePreserving (fun p : β × γ => (p.1 + g p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have h1 : MeasurePreserving (fun p : γ × β => (p.1, p.2 + g p.1)) (ν.prod μ) (ν.prod μ) :=
    measurePreserving_skewProduct_snd ν μ (fun x y => y + g x) (measurable_snd.add (hg.comp measurable_fst))
      (fun x => measurePreserving_add_right μ (g x))
  have := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp (h1.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  exact this
end Gen

instance isAddHaarMeasure_split_dx : Q.D.dx.IsAddHaarMeasure := Q.D.haar
instance scPi {ι : Type} [Fintype ι] : SecondCountableTopology (ι → Q.x.K) := inferInstance
instance bPi {ι : Type} [Fintype ι] : BorelSpace (ι → Q.x.K) := inferInstance
instance sigmaFinite_pi_qmeas {ι : Type} [Fintype ι] : SigmaFinite (Measure.pi fun _ : ι => Q.splitQuotientMeasure) := inferInstance
instance sigmaFinite_pi_dx {ι : Type} [Fintype ι] : SigmaFinite (Measure.pi fun _ : ι => Q.D.dx) := inferInstance

section Cont
variable {n r j a : ℕ}

theorem continuous_mulVec_entry (v : Fin r → Q.x.K) (p : Fin (j - r)) :
    Continuous (fun X : Fin (j - r) × Fin r → Q.x.K => xv Q X v p) :=
  continuous_finset_sum _ fun m _ => (continuous_apply _).mul continuous_const

theorem continuous_sectionRowEntry (b : Fin (n - r)) : Continuous (fun yk : QL.TYk n r j → Q.x.K => sectionRowEntry Q n r j yk b) := by
  by_cases h1 : b.val = j - r
  · simp only [sectionRowEntry, if_pos h1]; exact continuous_const
  · by_cases h2 : (j - r < b.val ∧ r ≤ j ∧ 2 * r ≤ n ∧ n ≤ j + r)
    · simp only [sectionRowEntry, if_neg h1, dif_pos h2]; exact continuous_apply _
    · simp only [sectionRowEntry, if_neg h1, dif_neg h2]; exact continuous_const

theorem continuous_sectionRowTail (t : Fin (n - (j - 1) - 1)) : Continuous (fun yk : QL.TYk n r j → Q.x.K => sectionRowTail Q n r j yk t) := by
  by_cases h : j - r + t.val < n - r
  · simp only [sectionRowTail, dif_pos h]; exact continuous_sectionRowEntry Q _
  · simp only [sectionRowTail, dif_neg h]; exact continuous_const

theorem continuous_zrow (v : Fin r → Q.x.K) : Continuous (fun yk : QL.TYk n r j → Q.x.K => columnRowProduct Q n r j v yk) :=
  continuous_pi fun p => continuous_const.mul (continuous_sectionRowTail Q p.2)

theorem cont_newX {R : ℕ} (c : Fin a → Q.x.K) : Continuous (newX Q c : (Fin R × Fin r → Q.x.K) → _) := by
  refine continuous_pi fun p => ?_
  by_cases hp : p.2.val = a
  · simp only [newX, if_pos hp]
    refine (continuous_apply p).add (continuous_finset_sum _ fun k _ => ?_)
    by_cases hk : k.val < a
    · simp only [dif_pos hk]; exact (continuous_apply _).mul continuous_const
    · simp only [dif_neg hk]; exact continuous_const
  · simp only [newX, if_neg hp, add_zero]; exact continuous_apply p

theorem continuous_columnMatrix_mul {m : ℕ} (c : Fin a → Q.x.K) : Continuous (zC Q c : (Fin r × Fin m → Q.x.K) → _) := by
  refine continuous_pi fun p => ?_
  by_cases hp : p.1.val < a ∧ a < r
  · simp only [zC, dif_pos hp]; exact (continuous_apply p).sub (continuous_const.mul (continuous_apply _))
  · simp only [zC, dif_neg hp, sub_zero]; exact continuous_apply p

theorem cont_movedUpperCoords (v : Fin r → Q.x.K) :
    Continuous (fun q : (QL.TYd n r j → Q.x.K) × ((Fin (j - r) × Fin r → Q.x.K) × (QL.TYk n r j → Q.x.K)) =>
      movedUpperCoords Q n r j v q.1 q.2.1 q.2.2) := by
  refine continuous_pi fun p => ?_
  simp only [movedUpperCoords]
  refine ((continuous_apply p).comp continuous_fst).sub (Continuous.mul ?_ ((continuous_sectionRowEntry Q _).comp (continuous_snd.snd)))
  by_cases h : p.1.1.val < j - r
  · simp only [dif_pos h]; exact (continuous_mulVec_entry Q v _).comp continuous_snd.fst
  · simp only [dif_neg h]; exact continuous_const
end Cont

section MP
variable {n r j a : ℕ}

theorem mp_newX {R : ℕ} (c : Fin a → Q.x.K) :
    MeasurePreserving (newX Q c : (Fin R × Fin r → Q.x.K) → _) (Measure.pi fun _ => Q.splitQuotientMeasure) (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  have hc : Continuous (fun (X : Fin R × Fin r → Q.x.K) (i : Fin R × Fin r) =>
      -∑ k : Fin r, (if h : k.val < a then X (i.1, k) * c ⟨k.val, h⟩ else 0)) := by
    refine continuous_pi fun i => (continuous_finset_sum _ fun k _ => ?_).neg
    by_cases hk : k.val < a
    · simp only [dif_pos hk]; exact (continuous_apply _).mul continuous_const
    · simp only [dif_neg hk]; exact continuous_const
  have := ArtinGaloisProofs.InertUnramifiedVector.shear_one Q.splitQuotientMeasure (fun i : Fin R × Fin r => i.2.val = a) _ hc (by
    intro A B hAB i _
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < a
    · rw [dif_pos hk, dif_pos hk, hAB (i.1, k) (by simp only; omega)]
    · rw [dif_neg hk, dif_neg hk])
  convert this using 1
  funext X i
  simp only [newX]
  by_cases hi : i.2.val = a
  · rw [if_pos hi, if_pos hi, sub_neg_eq_add]
  · rw [if_neg hi, if_neg hi, add_zero]

theorem measurePreserving_columnMatrix_mul {m : ℕ} (c : Fin a → Q.x.K) :
    MeasurePreserving (zC Q c : (Fin r × Fin m → Q.x.K) → _) (Measure.pi fun _ => Q.D.dx) (Measure.pi fun _ => Q.D.dx) := by
  have hc : Continuous (fun (z : Fin r × Fin m → Q.x.K) (i : Fin r × Fin m) =>
      if h : i.1.val < a ∧ a < r then c ⟨i.1.val, h.1⟩ * z (⟨a, h.2⟩, i.2) else 0) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i.1.val < a ∧ a < r
    · simp only [dif_pos hi]; exact continuous_const.mul (continuous_apply _)
    · simp only [dif_neg hi]; exact continuous_const
  have := ArtinGaloisProofs.InertUnramifiedVector.shear_one Q.D.dx (fun i : Fin r × Fin m => i.1.val < a) _ hc (by
    intro A B hAB i _
    by_cases hi : i.1.val < a ∧ a < r
    · simp only [dif_pos hi]; rw [hAB _ (by simp only; omega)]
    · simp only [dif_neg hi])
  convert this using 1
  funext z i
  simp only [zC]
  by_cases hi : i.1.val < a
  · rw [if_pos hi]
  · rw [if_neg hi, dif_neg (fun h => hi h.1), sub_zero]

theorem mp1 (c : Fin a → Q.x.K) :
    MeasurePreserving (fun q : MixedParameterSpace Q n r j => (newX Q c q.1, q.2)) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) := by
  unfold MixedParameterMeasure
  exact (mp_newX Q c).prod (MeasurePreserving.id _)

abbrev remainingProductMeasure (n r j : ℕ) : Measure (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
    ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) :=
  ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

theorem mp2fib (v : Fin r → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) :
    MeasurePreserving (fun p : (QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
      ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) => (movedUpperCoords Q n r j v p.1 X p.2.1.1, p.2))
      ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (remainingProductMeasure Q n r j))
      ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (remainingProductMeasure Q n r j)) := by
  have hg : Measurable (fun rest : ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
      ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) =>
        fun p : QL.TYd n r j => -((if h : p.1.1.val < j - r then xv Q X v ⟨p.1.1.val, h⟩ else 0) * sectionRowEntry Q n r j rest.1.1 p.1.2)) :=
    Continuous.measurable (continuous_pi fun p => (Continuous.mul continuous_const ((continuous_sectionRowEntry Q _).comp continuous_fst.fst)).neg)
  have := measurePreserving_shear_fst (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure) (remainingProductMeasure Q n r j) _ hg
  convert this using 1
  funext p
  refine Prod.ext ?_ rfl
  funext t
  show movedUpperCoords Q n r j v p.1 X p.2.1.1 t = p.1 t + _
  simp only [movedUpperCoords, sub_eq_add_neg]

theorem mp2meas (v : Fin r → Q.x.K) :
    Measurable (Function.uncurry fun (X : Fin (j - r) × Fin r → Q.x.K)
      (p : (QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
        ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)))) => (movedUpperCoords Q n r j v p.1 X p.2.1.1, p.2)) := by
  refine Measurable.prodMk ?_ measurable_snd.snd
  exact (cont_movedUpperCoords Q v).measurable.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.fst.fst))

theorem mp2 (v : Fin r → Q.x.K) :
    MeasurePreserving (fun q : MixedParameterSpace Q n r j => (q.1, (movedUpperCoords Q n r j v q.2.1 q.1 q.2.2.1.1, q.2.2))) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) :=
  measurePreserving_skewProduct_snd (Measure.pi fun _ => Q.splitQuotientMeasure) ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (remainingProductMeasure Q n r j)) _ (mp2meas Q v) (mp2fib Q v)

theorem mp3' (v : Fin r → Q.x.K) (c : Fin a → Q.x.K) :
    MeasurePreserving (fun p : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
      (p.1, fun t => columnRowProduct Q n r j v p.1 t + zC Q c p.2 t))
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) := by
  refine measurePreserving_skewProduct_snd _ _ (fun yk z => fun t => columnRowProduct Q n r j v yk t + zC Q c z t) ?_ (fun yk => ?_)
  · exact Continuous.measurable (continuous_pi fun t => ((continuous_apply t).comp ((continuous_zrow Q v).comp continuous_fst)).add
      ((continuous_apply t).comp ((continuous_columnMatrix_mul Q c).comp continuous_snd)))
  · exact (measurePreserving_add_left (Measure.pi fun _ => Q.D.dx) (columnRowProduct Q n r j v yk)).comp (measurePreserving_columnMatrix_mul Q c)

theorem mp4' (v : Fin r → Q.x.K) :
    MeasurePreserving (fun p : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
      (p.1, fun t => columnRowProduct Q n r j v p.1 t + p.2 t))
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) := by
  refine measurePreserving_skewProduct_snd _ _ (fun (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) => fun t => columnRowProduct Q n r j v yk t + z t) ?_ (fun yk => ?_)
  · exact Continuous.measurable (continuous_pi fun t => ((continuous_apply t).comp ((continuous_zrow Q v).comp continuous_fst)).add
      ((continuous_apply t).comp continuous_snd))
  · exact measurePreserving_add_left (Measure.pi fun _ => Q.D.dx) (columnRowProduct Q n r j v yk)

theorem mp3 (v : Fin r → Q.x.K) (c : Fin a → Q.x.K) :
    MeasurePreserving (fun q : MixedParameterSpace Q n r j => (q.1, (q.2.1, ((q.2.2.1.1, fun t => columnRowProduct Q n r j v q.2.2.1.1 t + zC Q c q.2.2.1.2 t),
      q.2.2.2)))) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) := by
  unfold MixedParameterMeasure
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((mp3' Q v c).prod (MeasurePreserving.id _)))

theorem mp4 (v : Fin r → Q.x.K) :
    MeasurePreserving (fun q : MixedParameterSpace Q n r j => (q.1, (q.2.1, (q.2.2.1, (q.2.2.2.1, fun t => columnRowProduct Q n r j v q.2.2.2.1 t + q.2.2.2.2 t)))))
      (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) := by
  unfold MixedParameterMeasure
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (mp4' Q v)))

theorem mpS (c : Fin a → Q.x.K) : MeasurePreserving (ColumnMoveMap Q n r j a c) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) :=
  (mp4 Q (cHat Q r c)).comp ((mp3 Q (cHat Q r c) c).comp ((mp2 Q (cHat Q r c)).comp (mp1 Q c)))
end MP
end ArtinGaloisProofs.ColumnMove
