import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Operator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.IdempotentImage

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
  {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
  (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
  (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))

theorem sliceIdempotentMatrix_eq : sliceIdempotentMatrix X J = X.eK.map (gaussFieldToSliceGaussField J hJ) := by
  ext i j
  simp [sliceIdempotentMatrix, gaussPointOperatorData.eK, gaussFieldToSliceGaussField_alg]

theorem sliceIdempotentMatrix_idem : sliceIdempotentMatrix X J * sliceIdempotentMatrix X J = sliceIdempotentMatrix X J := by
  have h : sliceIdempotentMatrix X J =
      X.e.map ((algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).comp J) :=
    rfl
  rw [h, ← Matrix.map_mul, X.e_idem]

theorem sliceIdempotentMatrix_trace : (sliceIdempotentMatrix X J).trace = (m : tateGaussField F₁ 1 (fun _ => (1 : ℝ))) := by
  have h : (sliceIdempotentMatrix X J).trace =
      ((algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).comp J)
        X.e.trace := by
    simp [sliceIdempotentMatrix, Matrix.trace, map_sum]
  rw [h, X.e_tr, map_natCast]

theorem gaussFieldToSliceGaussField_mulVec (M : Matrix (Fin n) (Fin n) (tateGaussField C' g ρ)) (v : Fin n → tateGaussField C' g ρ) :
    (fun i => gaussFieldToSliceGaussField J hJ (M.mulVec v i)) = (M.map (gaussFieldToSliceGaussField J hJ)).mulVec (fun i => gaussFieldToSliceGaussField J hJ (v i)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem gaussFieldToSliceGaussField_stable [CharZero (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))]
    {b : Fin m → (Fin n → tateGaussField C' g ρ)} {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (hst : X.IsStable b A) :
    LinearIndependent (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (fun j i => gaussFieldToSliceGaussField J hJ (b j i)) ∧
      Submodule.span (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (Set.range fun j i => gaussFieldToSliceGaussField J hJ (b j i)) =
        LinearMap.range (sliceIdempotentMatrix X J).mulVecLin := by
  obtain ⟨hli, hsp, -⟩ := hst
  set K2 := tateGaussField F₁ 1 (fun _ => (1 : ℝ))
  set W := LinearMap.range (sliceIdempotentMatrix X J).mulVecLin
  have hmemV : ∀ j, b j ∈ X.V := fun j => hsp ▸ Submodule.subset_span ⟨j, rfl⟩
  have hin : ∀ j, (fun i => gaussFieldToSliceGaussField J hJ (b j i)) ∈ W := by
    intro j
    refine ⟨fun i => gaussFieldToSliceGaussField J hJ (b j i), ?_⟩
    change (sliceIdempotentMatrix X J).mulVec _ = _
    rw [sliceIdempotentMatrix_eq X J hJ, ← gaussFieldToSliceGaussField_mulVec, (X.mem_V).1 (hmemV j)]
  have hspan : W ≤ Submodule.span K2 (Set.range fun j i => gaussFieldToSliceGaussField J hJ (b j i)) := by
    rintro v ⟨w, rfl⟩
    change (sliceIdempotentMatrix X J).mulVec w ∈ _
    have hcol : ∀ l, (fun i => sliceIdempotentMatrix X J i l) ∈
        Submodule.span K2 (Set.range fun j i => gaussFieldToSliceGaussField J hJ (b j i)) := by
      intro l
      have hl : (fun i => X.eK i l) ∈ X.V := (X.mem_V).2 (by
        funext i
        have := congrFun (congrFun X.eK_mul_self i) l
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
      rw [← hsp] at hl
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hl
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => gaussFieldToSliceGaussField J hJ (c j), ?_⟩
      funext i
      have := congrArg (fun v => gaussFieldToSliceGaussField J hJ (v i)) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this, sliceIdempotentMatrix_eq X J hJ, Matrix.map_apply]
    have e : (sliceIdempotentMatrix X J).mulVec w = ∑ l, w l • fun i => sliceIdempotentMatrix X J i l := by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hcol l)
  have hspeq : Submodule.span K2 (Set.range fun j i => gaussFieldToSliceGaussField J hJ (b j i)) = W :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hin j)) hspan
  obtain ⟨B⟩ := nonempty_basis_range_idempotent_of_trace (sliceIdempotentMatrix X J) (sliceIdempotentMatrix_idem X J) (sliceIdempotentMatrix_trace X J)
  refine ⟨?_, hspeq⟩
  have hfr : Module.finrank K2 W = m := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  let v : Fin m → W := fun j => ⟨_, hin j⟩
  have hv : ⊤ ≤ Submodule.span K2 (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.map W.subtype (Submodule.span K2 (Set.range v)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      change x ∈ Submodule.span K2 (Set.range fun j i => gaussFieldToSliceGaussField J hJ (b j i))
      rw [hspeq]; exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]; exact hy
  have hli' := linearIndependent_of_top_le_span_of_card_eq_finrank hv (by rw [Fintype.card_fin, hfr])
  exact LinearIndependent.map' hli' W.subtype (Submodule.ker_subtype W) |>.comp id Function.injective_id

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
