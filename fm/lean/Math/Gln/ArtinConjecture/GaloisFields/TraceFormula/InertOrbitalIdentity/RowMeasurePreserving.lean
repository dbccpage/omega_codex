import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.QuotientCoordinates
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open LocalCorrespondence LocalCorrespondence.LF
attribute [local instance] LocalCorrespondence.Ms.haar

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

theorem curry_mp (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ x.K) (Measure.pi fun _ : ι × κ => D.dx)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => D.dx) := by
  have h : Measure.pi (fun _ : ι × κ => D.dx) =
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => D.dx).map (MeasurableEquiv.curry ι κ x.K).symm := by
    refine Measure.pi_eq fun s hs => ?_
    rw [MeasurableEquiv.map_apply]
    have : (MeasurableEquiv.curry ι κ x.K).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext f; simp [MeasurableEquiv.coe_curry_symm, Set.mem_univ_pi, Prod.forall]
    rw [this, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Finset.univ_product_univ, Finset.prod_product]
  rw [h]
  exact (MeasurableEquiv.curry ι κ x.K).symm.measurable.measurePreserving _ |>.symm _

theorem tri_mp : ∀ (r : ℕ) (T : Matrix (Fin r) (Fin r) x.K), (∀ i j, j < i → T i j = 0) → (∀ i, T i i = 1) →
    MeasurePreserving (fun v => Matrix.vecMul v T) (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx)
  | 0, T, _, _ => by
    have : (fun v : Fin 0 → x.K => Matrix.vecMul v T) = id := funext fun v => Subsingleton.elim _ _
    rw [this]; exact MeasurePreserving.id _
  | r + 1, T, hT, hd => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => x.K) (Fin.last r)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => D.dx) (Fin.last r)
    set T' : Matrix (Fin r) (Fin r) x.K := T.submatrix Fin.castSucc Fin.castSucc
    have ih := tri_mp r T' (fun i j h => hT _ _ (Fin.castSucc_lt_castSucc_iff.2 h)) (fun i => hd _)
    set c : Fin r → x.K := fun j => T (Fin.castSucc j) (Fin.last r)
    have hsk : MeasurePreserving (fun p : (Fin r → x.K) × x.K => (Matrix.vecMul p.1 T', c ⬝ᵥ p.1 + p.2))
        ((Measure.pi fun _ => D.dx).prod D.dx) ((Measure.pi fun _ => D.dx).prod D.dx) :=
      ih.skew_product (by fun_prop) (Filter.Eventually.of_forall fun v => (measurePreserving_add_left D.dx _).map_eq)
    have hmid : MeasurePreserving (fun p : x.K × (Fin r → x.K) => (p.1 + c ⬝ᵥ p.2, Matrix.vecMul p.2 T'))
        (D.dx.prod (Measure.pi fun _ => D.dx)) (D.dx.prod (Measure.pi fun _ => D.dx)) := by
      have := (Measure.measurePreserving_swap.comp hsk).comp Measure.measurePreserving_swap
      convert this using 1
      funext p; simp [add_comm]
    have hfun : (fun v => Matrix.vecMul v T) = e.symm ∘ (fun p : x.K × (Fin r → x.K) =>
        (p.1 + c ⬝ᵥ p.2, Matrix.vecMul p.2 T')) ∘ e := by
      funext v
      apply e.injective
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · simp only [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.coe_mk, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk]
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hd, c, add_comm, Fin.removeNth_last, Fin.init, mul_comm]
      · funext j
        simp only [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.coe_mk, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk]
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, T', Fin.removeNth_last, Fin.init,
          hT (Fin.last r) (Fin.castSucc j) (Fin.castSucc_lt_last j)]
    rw [hfun]
    exact (he.symm _).comp (hmid.comp he)

theorem measurePreserving_neg_vecMul_unitriangular {r : ℕ} (T : Matrix (Fin r) (Fin r) x.K) (hT : ∀ i j, j < i → T i j = 0) (hd : ∀ i, T i i = 1) :
    MeasurePreserving (fun v => -Matrix.vecMul v T) (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx) :=
  (measurePreserving_pi (fun _ : Fin r => D.dx) (fun _ => D.dx) (fun _ => Measure.measurePreserving_neg D.dx)).comp
    (tri_mp D r T hT hd)

theorem rows_mp (ι κ : Type) [Fintype ι] [Fintype κ] (f : (κ → x.K) → κ → x.K)
    (hf : MeasurePreserving f (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx)) :
    MeasurePreserving (fun (p : ι × κ → x.K) (ic : ι × κ) => f (fun c => p (ic.1, c)) ic.2)
      (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx) := by
  have h := ((curry_mp D ι κ).symm _).comp ((measurePreserving_pi _ _ fun _ : ι => hf).comp (curry_mp D ι κ))
  convert h using 1
  funext p ic
  simp [MeasurableEquiv.coe_curry, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rfl

end ArtinGaloisProofs.a5_x2
