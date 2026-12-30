import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightFibrewise
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.JointIntegrability
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.StepAssembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

def columnIndexSumEquiv {r m m' : ℕ} (hm : m' = m + 1) : (Fin r × Fin m) ⊕ Fin r ≃ Fin r × Fin m' where
  toFun := Sum.elim (fun t => (t.1, ⟨t.2.val + 1, by omega⟩)) (fun i => (i, ⟨0, by omega⟩))
  invFun t := if h : t.2.val = 0 then Sum.inr t.1 else Sum.inl (t.1, ⟨t.2.val - 1, by have := t.2.isLt; omega⟩)
  left_inv := by
    rintro (⟨a, b⟩ | a)
    · simp
    · simp
  right_inv := by
    rintro ⟨a, b⟩
    by_cases hb : b.val = 0
    · simp only [hb, dite_true, Sum.elim_inr, Prod.mk.injEq, true_and]; exact Fin.ext hb.symm
    · simp only [hb, dite_false, Sum.elim_inl, Prod.mk.injEq, true_and]; ext; simp; omega

theorem measurePreserving_column_merge {K : Type} [MeasurableSpace K] (ν : Measure K) [SigmaFinite ν] {r m m' : ℕ} (hm : m' = m + 1) :
    MeasurePreserving (fun q : (Fin r × Fin m → K) × (Fin r → K) => fun t : Fin r × Fin m' =>
        if h : t.2.val = 0 then q.2 t.1 else q.1 (t.1, ⟨t.2.val - 1, by have := t.2.isLt; omega⟩))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  let Ψ := (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin r × Fin m) ⊕ Fin r => K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin m' => K) (columnIndexSumEquiv hm))
  have hΨ : MeasurePreserving Ψ ((Measure.pi fun _ : Fin r × Fin m => ν).prod (Measure.pi fun _ : Fin r => ν))
      (Measure.pi fun _ => ν) :=
    (measurePreserving_piCongrLeft (fun _ : Fin r × Fin m' => ν) (columnIndexSumEquiv hm)).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : (Fin r × Fin m) ⊕ Fin r => ν)
  convert hΨ using 1
  funext q t
  obtain ⟨s, rfl⟩ := (columnIndexSumEquiv hm).surjective t
  show _ = MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin m' => K) (columnIndexSumEquiv hm) _ ((columnIndexSumEquiv hm) s)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases s with ⟨a, b⟩ | a
  · simp [columnIndexSumEquiv]; rfl
  · simp [columnIndexSumEquiv]; rfl

theorem measurePreserving_prod_prod_shuffle {M N M' N' : Type} [MeasurableSpace M] [MeasurableSpace N] [MeasurableSpace M'] [MeasurableSpace N']
    (μM : Measure M) (μN : Measure N) (μM' : Measure M') (μN' : Measure N') [SFinite μM] [SFinite μN] [SFinite μM']
    [SFinite μN'] :
    MeasurePreserving (fun q : (M × N) × (M' × N') => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μM.prod μN).prod (μM'.prod μN')) ((μM.prod μM').prod (μN.prod μN')) := by
  have h1 := measurePreserving_prodAssoc μM μN (μM'.prod μN')
  have h2 := (MeasurePreserving.id μM).prod (measurePreserving_prodAssoc μN μM' μN').symm
  have h3 := (MeasurePreserving.id μM).prod ((Measure.measurePreserving_swap (μ := μN) (ν := μM')).prod
    (MeasurePreserving.id μN'))
  have h4 := (MeasurePreserving.id μM).prod (measurePreserving_prodAssoc μM' μN μN')
  have h5 := (measurePreserving_prodAssoc μM μM' (μN.prod μN')).symm
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  funext ⟨⟨a, b⟩, c, d⟩
  rfl

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem splitQuotientMeasure_haar : Q.splitQuotientMeasure.IsAddHaarMeasure := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  unfold QS.splitQuotientMeasure
  refine Measure.IsAddHaarMeasure.smul Q.D.dx ?_ ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (split_two_mul_delta_ne_zero Q)) _)).ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mergeP_mp (n r j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    MeasurePreserving (fun q => mergeP Q q.1 q.2) ((Q.FactoredOrbitalMeasure n r j).prod (muP Q.D r)) (MixedParameterMeasure Q n r j) := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar Q
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := inferInstance
  have hz := measurePreserving_column_merge Q.D.dx (r := r) (m := n - j - 1) (m' := n - (j - 1) - 1) (by omega)
  have h5 := ((MeasurePreserving.id (Measure.pi fun _ : QL.TYk n r j => Q.D.dx)).prod hz).comp
    (measurePreserving_prodAssoc (Measure.pi fun _ : QL.TYk n r j => Q.D.dx)
      (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx) (Measure.pi fun _ : Fin r => Q.D.dx))
  have h1 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure)
    ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod
      (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx)).prod
        ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx))))
    (muP Q.D r)
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure)).prod
    (measurePreserving_prodAssoc (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure)
      (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx)).prod
        ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx)))
      (muP Q.D r))
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure)).prod
    ((MeasurePreserving.id (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure)).prod
      (measurePreserving_prod_prod_shuffle ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx))
        ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.D.dx))
        (Measure.pi fun _ : Fin r => Q.D.dx) (Measure.pi fun _ : Fin r => Q.D.dx)))
  have h4 := (MeasurePreserving.id (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure)).prod
    ((MeasurePreserving.id (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure)).prod (h5.prod h5))
  have key := h4.comp (h3.comp (h2.comp h1))
  unfold QS.FactoredOrbitalMeasure MixedParameterMeasure
  convert key using 1
  funext ⟨⟨a, b, ⟨c1, z1⟩, c2, z2⟩, ζ1, ζ2⟩
  rfl

def prodProdCommEquiv (M N M' N' : Type) [MeasurableSpace M] [MeasurableSpace N] [MeasurableSpace M'] [MeasurableSpace N'] :
    (M × N) × (M' × N') ≃ᵐ (M × M') × (N × N') :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl M)
    (MeasurableEquiv.prodAssoc.symm.trans ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl N')).trans MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm)

def zmE {K : Type} [MeasurableSpace K] {r m m' : ℕ} (hm : m' = m + 1) :
    (Fin r × Fin m → K) × (Fin r → K) ≃ᵐ (Fin r × Fin m' → K) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin r × Fin m) ⊕ Fin r => K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin m' => K) (columnIndexSumEquiv hm))

def mergeE (n r j : ℕ) (hm : n - (j - 1) - 1 = n - j - 1 + 1) :
    ((Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) ×
      (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))) ×
      ((Fin r → Q.x.K) × (Fin r → Q.x.K)) ≃ᵐ MixedParameterSpace Q n r j :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (prodProdCommEquiv _ _ _ _))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.prodCongr (MeasurableEquiv.prodAssoc.trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (zmE hm)))
        (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (zmE hm))))))))

theorem columnMergeEquiv_apply {K : Type} [MeasurableSpace K] {r m m' : ℕ} (hm : m' = m + 1) (q : (Fin r × Fin m → K) × (Fin r → K)) :
    zmE hm q = fun t : Fin r × Fin m' =>
      if h : t.2.val = 0 then q.2 t.1 else q.1 (t.1, ⟨t.2.val - 1, by have := t.2.isLt; omega⟩) := by
  funext t
  obtain ⟨s, rfl⟩ := (columnIndexSumEquiv hm).surjective t
  show MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin m' => K) (columnIndexSumEquiv hm) _ ((columnIndexSumEquiv hm) s) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases s with ⟨a, b⟩ | a
  · simp [columnIndexSumEquiv]; rfl
  · simp [columnIndexSumEquiv]; rfl

theorem mergeE_apply (n r j : ℕ) (hm : n - (j - 1) - 1 = n - j - 1 + 1) (q) : mergeE Q n r j hm q = mergeP Q q.1 q.2 := by
  obtain ⟨⟨a, b, ⟨c1, z1⟩, c2, z2⟩, ζ1, ζ2⟩ := q
  change (a, (b, ((c1, zmE hm (z1, ζ1)), (c2, zmE hm (z2, ζ2))))) = _
  rw [columnMergeEquiv_apply, columnMergeEquiv_apply]
  rfl

end

end ArtinGaloisProofs.SplitOrbitStepPositive
