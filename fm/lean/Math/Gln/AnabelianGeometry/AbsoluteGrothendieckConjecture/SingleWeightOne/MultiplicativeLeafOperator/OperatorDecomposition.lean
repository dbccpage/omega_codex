import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizIdentity

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

theorem leibnizDerivativeData_trivial (D : leibnizDerivativeData Y a H U c Th E) :
    leibnizDerivativeData Y a H (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) c E E where
  hR := one_pos
  hY := D.hY
  hι := D.hι
  hc0 := D.hc0
  hc1 := D.hc1
  hmul := D.hmul
  h1 := D.h1
  hU := fun σ v hv i => by
    rw [leafModuleMatrix_one]
    unfold cocycleTwistedAction₂
    rw [Matrix.one_mulVec]
    exact D.h1 σ _ (hv i)
  hχ := D.hχ
  hχne := D.hχne
  hTh := D.hE
  hE := D.hE
  dTh := D.dE
  dE := D.dE

theorem act_trivial_leafModuleMatrix (σ : padicInertiaSubgroup p) (f : S.PS) :
    cocycleTwistedAction₂ Y (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g)))) σ (fun _ => f) =
      fun _ => Y.act σ f := by
  rw [leafModuleMatrix_one]; unfold cocycleTwistedAction₂; rw [Matrix.one_mulVec]

theorem vectorGaussNorm_fin_one_zero (r : ℝ) : vectorGaussNorm r (fun _ : Fin 1 => (0 : S.PS)) = 0 := by
  rw [vectorGaussNorm_fin_one]
  have := gaussNorm_equalRadius_C (g := S.g) (r := r) (p := p) 0
  rwa [map_zero, norm_zero] at this

theorem sF_differentiable_deriv_sF (D : leibnizDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF) :
    hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))))
      (fun _ => Y.sF) (fun _ => Y.sF) := by
  refine ⟨fun _ => Y.leafCoord_mem _ hrad, fun _ => Y.leafCoord_mem _ hrad, H, hH, le_rfl, ?_, ?_⟩
  · intro σ _ hχ1
    rw [act_trivial_leafModuleMatrix, hsF σ, hχ1, map_one, map_one, one_mul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [act_trivial_leafModuleMatrix]
    have hne := D.hχne σ hσ.2
    have e : (fun _ : Fin 1 => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y.act σ Y.sF) 0 -
        (fun _ : Fin 1 => Y.sF) 0) - (fun _ : Fin 1 => Y.sF) 0) = fun _ => (0 : S.PS) := by
      funext _
      simp only
      rw [hsF σ, ← sub_one_mul, ← map_one C, ← map_sub C, ← map_one S.ι, ← map_sub S.ι,
        ← mul_assoc, ← map_mul C, inv_mul_cancel₀ hne, map_one, one_mul, sub_self]
    rw [show (fun i : Fin 1 => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y.act σ Y.sF) i -
        (fun _ : Fin 1 => Y.sF) i) - (fun _ : Fin 1 => Y.sF) i) =
        (fun _ : Fin 1 => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y.act σ Y.sF) 0 -
        (fun _ : Fin 1 => Y.sF) 0) - (fun _ : Fin 1 => Y.sF) 0) from rfl, e, vectorGaussNorm_fin_one_zero]

theorem uF_differentiable_deriv_zero (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (huF : ∀ σ l, Y.act σ (Y.uF l) = Y.uF l) (l : Fin S.e) :
    hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))))
      (fun _ => Y.uF l) (fun _ => 0) := by
  refine ⟨fun _ => Y.leafFunctionMem _ hrad l, fun _ => Subring.zero_mem _, H, hH, le_rfl, ?_, ?_⟩
  · intro σ _ _
    rw [act_trivial_leafModuleMatrix, huF σ l]
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun σ => ?_)
    simp only
    rw [act_trivial_leafModuleMatrix]
    have e : (fun i : Fin 1 => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y.act σ (Y.uF l)) i -
        (fun _ : Fin 1 => Y.uF l) i) - (fun _ : Fin 1 => (0 : S.PS)) i) = fun _ => (0 : S.PS) := by
      funext _
      simp only
      rw [huF σ l, sub_self, mul_zero, sub_zero]
    rw [e, vectorGaussNorm_fin_one_zero]

theorem derivativeOnFunction_eq_mul_deriv (D : leibnizDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF)
    (huF : ∀ σ l, Y.act σ (Y.uF l) = Y.uF l) :
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖, derivativeOnFunction c E f = Y.sF * Y.ds f := by
  have D1 := leibnizDerivativeData_trivial D
  set T := tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ with hTdef
  have hEs : derivativeOnFunction c E Y.sF = Y.sF := by
    have := derivative_eq_seriesOperatorOfMatrix one_pos D.hY D.hι D.hc0 D.hc1 D.dE (sF_differentiable_deriv_sF D hH hrad hsF)
    exact (congrFun this 0).symm
  have hEu : ∀ l, derivativeOnFunction c E (Y.uF l) = 0 := by
    intro l
    have := derivative_eq_seriesOperatorOfMatrix one_pos D.hY D.hι D.hc0 D.hc1 D.dE (uF_differentiable_deriv_zero hH hrad huF l)
    exact (congrFun this 0).symm
  refine bounded_derivation_eq_mul_ds_of_coordinates D.hc0 D.hc1 (derivativeOnFunction c E) (fun f hf => (derivativeOnFunction_mem D hf).1) ?_ ?_ ?_ ?_
    Y.sF (Y.leafCoord_mem _ hrad) Y.ds Y.cs Y.gc Y.gc_int Y.derivationEq
    (Fin.cons Y.sF Y.uF) ?_ Y.lin_basis ?_
  · intro f hf f' hf'
    unfold derivativeOnFunction
    rw [show (fun _ : Fin 1 => f + f') = (fun _ : Fin 1 => f) + (fun _ : Fin 1 => f') from rfl,
      seriesOperatorOfMatrix_add c D.hc0 D.hE (fun _ => hf) (fun _ => hf')]
    rfl
  · intro a' f _
    unfold derivativeOnFunction
    rw [show (fun _ : Fin 1 => C a' * f) = (fun i : Fin 1 => C a' * (fun _ : Fin 1 => f) i) from rfl,
      seriesOperatorOfMatrix_smul]
  · exact ⟨matrixSupNorm E, fun f hf => (derivativeOnFunction_mem D hf).2⟩
  · intro f hf f' hf'
    have := seriesOperator_leibniz D1 f hf (fun _ => f') (fun _ => hf')
    exact congrFun this 0
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact Y.leafCoord_mem _ hrad
    · exact Y.leafFunctionMem _ hrad l
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [Fin.cons_zero]
      rw [hEs, Y.leafDeriv_leafCoord, mul_one]
    · simp only [Fin.cons_succ]
      rw [hEu l, Y.leafDeriv_transverseCoord l, mul_zero]

def connectionMatrixOfOperator (c : ℂ_[p]) (Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) S.PS :=
  fun i j => seriesOperatorOfMatrix c Th (Pi.single j 1) i

theorem single_one_mem_tateAlgebraEqualRadius (j : Fin R) (i : Fin R) :
    (Pi.single j (1 : S.PS) : Fin R → S.PS) i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ := by
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
  · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _

theorem connectionMatrixOfOperator_mem (D : leibnizDerivativeData Y a H U c Th E) (i j : Fin R) :
    connectionMatrixOfOperator c Th i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (connectionMatrixOfOperator c Th i j) ≤ matrixSupNorm Th := by
  obtain ⟨h1, h2⟩ := seriesOperatorOfMatrix_mem' D (fun i => single_one_mem_tateAlgebraEqualRadius (S := S) (c := c) j i)
  refine ⟨h1 i, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (h2.trans ?_)⟩
  refine mul_le_of_le_one_right (matrixSupNorm_nonneg _) (vectorGaussNorm_le_of_forall_le₂ zero_le_one fun k => ?_)
  by_cases hkj : k = j
  · subst hkj; rw [Pi.single_eq_same, ← map_one C, gaussNorm_equalRadius_C, norm_one]
  · rw [Pi.single_eq_of_ne hkj, ← map_zero C, gaussNorm_equalRadius_C, norm_zero]; exact zero_le_one

theorem eq_sum_mul_single_one (v : Fin R → S.PS) :
    v = fun i => ∑ j, C (1 : ℂ_[p]) * (v j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i) := by
  funext i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem single_sum2 (f : Fin R → S.PS) (i : Fin R) :
    ∑ j, f j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i = f i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem seriesOperatorOfMatrix_eq_add_connection (D : leibnizDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF)
    (huF : ∀ σ l, Y.act σ (Y.uF l) = Y.uF l) (v : Fin R → S.PS)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    seriesOperatorOfMatrix c Th v = fun i => Y.sF * Y.ds (v i) + (connectionMatrixOfOperator c Th).mulVec v i := by
  have hEe := derivativeOnFunction_eq_mul_deriv D hH hrad hsF huF
  have hmem : ∀ j i, v j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ :=
    fun j i => Subring.mul_mem _ (hv j) (single_one_mem_tateAlgebraEqualRadius j i)
  have h1 : seriesOperatorOfMatrix c Th v = fun i => ∑ j, C (1 : ℂ_[p]) *
      seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i) i := by
    have e := seriesOperatorOfMatrix_comb c D.hc0 D.hTh (Finset.univ : Finset (Fin R)) (fun _ => (1 : ℂ_[p]))
      (fun j (i : Fin R) => v j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i) hmem
    rw [← eq_sum_mul_single_one v] at e
    exact e
  rw [h1]
  funext i
  have hA : ∀ j, seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : S.PS) : Fin R → S.PS) i) i =
      derivativeOnFunction c E (v j) * (Pi.single j (1 : S.PS) : Fin R → S.PS) i +
        v j * seriesOperatorOfMatrix c Th (Pi.single j 1) i :=
    fun j => congrFun (seriesOperator_leibniz D (v j) (hv j) _ (fun i => single_one_mem_tateAlgebraEqualRadius j i)) i
  simp only [hA, map_one, one_mul]
  rw [Finset.sum_add_distrib, single_sum2 (fun j => derivativeOnFunction c E (v j)) i, hEe _ (hv i)]
  congr 1
  simp only [Matrix.mulVec, dotProduct, connectionMatrixOfOperator]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem connectionMatrixOfOperator_pinned (D : leibnizDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hrad : ‖c‖ ∈ admissibleNormRadii ℂ_[p] p)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF)
    (huF : ∀ σ l, Y.act σ (Y.uF l) = Y.uF l) :
    isSenOperatorAtRadius₃ Y ‖c‖ H (leafModuleMatrix U) (connectionMatrixOfOperator c Th) := by
  refine ⟨fun v w hvw => ?_, fun v hv ε hε => ?_⟩
  · rw [derivative_eq_seriesOperatorOfMatrix D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hvw,
      seriesOperatorOfMatrix_eq_add_connection D hH hrad hsF huF v hvw.1]
  · obtain ⟨k, b, u, -, hP, hlt⟩ := differentiable_vectors_span_dense D.hR D.hY D.hι D.hc0 D.hc1 D.dTh v hv ε hε
    exact ⟨k, b, u, hP, hlt⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
