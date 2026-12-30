import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.DefectLinearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

variable (p R) in
def isCoeffIsometryAt (c : ℂ_[p]) : Prop :=
  ∀ v : Fin R × ℕ → ℂ_[p], tendstoZeroCofinite p v →
    (∀ i, seqToPowerSeries p c v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seqToPowerSeries p c v) = vectorSupNorm p v

variable (p R) in
def isCoeffSurjectiveAt (c : ℂ_[p]) : Prop :=
  ∀ f : Fin R → (rankOneBaseCp p).PS, (∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) →
    ∃ v, tendstoZeroCofinite p v ∧ seqToPowerSeries p c v = f

variable (p) in
def logEulerDerivBoundedBy (hp3 : 3 ≤ p) (r Csd : ℝ) : Prop :=
  ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r,
    (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r ∧
    polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) ≤
      Csd * polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f

theorem op_T_mem {c : ℂ_[p]} (hD : isCoeffIsometryAt p R c) {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) (i j : Fin R) :
    columnSeriesMatrix p c Th i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ :=
  (hD _ (isNullColMatrix_tendsto_column hTh (j, 0))).1 i

theorem op_T_le {c : ℂ_[p]} (hD : isCoeffIsometryAt p R c) {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) (i j : Fin R) :
    polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => ‖c‖) (columnSeriesMatrix p c Th i j) ≤ matrixSupNorm Th := by
  have h := hD _ (isNullColMatrix_tendsto_column hTh (j, 0))
  calc _ ≤ vectorGaussNorm ‖c‖ (seqToPowerSeries p c (fun a => Th a (j, 0))) :=
        AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm ‖c‖ (seqToPowerSeries p c (fun a => Th a (j, 0))) i
    _ = vectorSupNorm p (fun a => Th a (j, 0)) := h.2
    _ ≤ matrixSupNorm Th :=
        op_vnorm_le (matrixSupNorm_nonneg _) fun a => norm_entry_le_matrixSupNorm hTh a (j, 0)

theorem senOperatorDefect_mem_bd (hp3 : 3 ≤ p) {c : ℂ_[p]} (hD : isCoeffIsometryAt p R c) {Csd : ℝ}
    (hCsd0 : 0 ≤ Csd) (hS : logEulerDerivBoundedBy p hp3 ‖c‖ Csd) [Nonempty (Fin R × ℕ)]
    {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]} (hTh : isNullColMatrix Th) {v : Fin R × ℕ → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) :
    (∀ i, senOperatorDefect p hp3 c Th v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (senOperatorDefect p hp3 c Th v) ≤
        (matrixSupNorm Th + Csd + matrixSupNorm Th) * vectorSupNorm p v := by
  have hρ : (0 : ℝ) ≤ ‖c‖ := norm_nonneg c
  set N := matrixSupNorm Th with hN
  set V := vectorSupNorm p v with hVdef
  have hN0 : 0 ≤ N := matrixSupNorm_nonneg _
  have hV0 : 0 ≤ V := op_vnorm_nonneg _
  obtain ⟨hAc0, hAle⟩ := op_app_c0 hTh hv
  obtain ⟨hAm, hAv⟩ := hD _ hAc0
  obtain ⟨hFm, hFv⟩ := hD _ hv
  set A := seqToPowerSeries p c (infiniteMatrixMulVec p Th v) with hA
  set F := seqToPowerSeries p c v with hF
  have hAb : vectorGaussNorm ‖c‖ A ≤ N * V := by rw [hAv]; exact hAle
  have hBm : ∀ i, logEulerDerivVec p hp3 F i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ := fun i =>
    (hS (F i) (hFm i)).1
  have hBb : vectorGaussNorm ‖c‖ (logEulerDerivVec p hp3 F) ≤ Csd * V := by
    refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le ‖c‖ _ (mul_nonneg hCsd0 hV0) (logEulerDerivVec p hp3 F) fun i => ?_
    refine (hS (F i) (hFm i)).2.trans ?_
    exact mul_le_mul_of_nonneg_left ((AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm ‖c‖ F i).trans hFv.le) hCsd0
  obtain ⟨hCm0, hCb0⟩ := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ ‖c‖ hρ (columnSeriesMatrix p c Th) N hN0
    (op_T_mem hD hTh) (op_T_le hD hTh) F hFm
  have hCm : ∀ i, (columnSeriesMatrix p c Th).mulVec F i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ := hCm0
  have hCb : vectorGaussNorm ‖c‖ ((columnSeriesMatrix p c Th).mulVec F) ≤ N * V :=
    le_trans hCb0 (mul_le_mul_of_nonneg_left hFv.le hN0)
  have hSum : ∀ i, (logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F) i ∈
      tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ := fun i => Subring.add_mem _ (hBm i) (hCm i)
  have hSb : vectorGaussNorm ‖c‖ (logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F) ≤
      max (vectorGaussNorm ‖c‖ (logEulerDerivVec p hp3 F)) (vectorGaussNorm ‖c‖ ((columnSeriesMatrix p c Th).mulVec F)) :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_add_le_max ‖c‖ hρ (logEulerDerivVec p hp3 F) ((columnSeriesMatrix p c Th).mulVec F) hBm hCm
  have hNeg : ∀ i, (-(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F)) i ∈
      tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ := fun i => Subring.neg_mem _ (hSum i)
  have hng : vectorGaussNorm ‖c‖ (-(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F)) =
      vectorGaussNorm ‖c‖ (logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F) :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_neg ‖c‖ _
  have hTot0 : vectorGaussNorm ‖c‖ (A + -(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F)) ≤
      max (vectorGaussNorm ‖c‖ A) (vectorGaussNorm ‖c‖ (-(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F))) :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_add_le_max ‖c‖ hρ A _ hAm hNeg
  have hTot : vectorGaussNorm ‖c‖ (A + -(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F)) ≤
      max (vectorGaussNorm ‖c‖ A) (vectorGaussNorm ‖c‖ (logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F)) := by
    rw [← hng]; exact hTot0
  have hPhi : senOperatorDefect p hp3 c Th v =
      A + -(logEulerDerivVec p hp3 F + (columnSeriesMatrix p c Th).mulVec F) := by
    unfold senOperatorDefect; rw [sub_eq_add_neg]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hPhi]; exact Subring.add_mem _ (hAm i) (hNeg i)
  · rw [hPhi]
    refine hTot.trans (max_le ?_ (hSb.trans (max_le ?_ ?_)))
    · nlinarith [mul_nonneg hCsd0 hV0, mul_nonneg hN0 hV0]
    · nlinarith [mul_nonneg hCsd0 hV0, mul_nonneg hN0 hV0]
    · nlinarith [mul_nonneg hCsd0 hV0, mul_nonneg hN0 hV0]

theorem op_X_mem (r : ℝ) : multFormalGroupCoord p ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
  show (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem op_X_mono1 (k : ℕ) (a : ℂ_[p]) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ_[p]) *
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) a =
    MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) (k + 1)) a := by
  rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul, ← Finsupp.single_add,
    add_comm 1 k]

theorem op_X_mono (k : ℕ) (a : ℂ_[p]) :
    multFormalGroupCoord p * seriesMonomial p k a = seriesMonomial p (k + 1) a :=
  op_X_mono1 k a

theorem op_C_mono1 (k : ℕ) (a b : ℂ_[p]) :
    (MvPowerSeries.C a : MvPowerSeries (Fin 1) ℂ_[p]) *
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) b =
    MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) (a * b) := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add]

theorem op_C_mono (k : ℕ) (a b : ℂ_[p]) :
    MvPowerSeries.C a * seriesMonomial p k b = seriesMonomial p k (a * b) :=
  op_C_mono1 k a b

theorem seriesMonomial_zero_one : seriesMonomial p 0 1 = 1 := by
  show MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) 0) (1 : ℂ_[p]) = 1
  rw [Finsupp.single_zero, MvPowerSeries.monomial_zero_eq_C_apply, map_one]

theorem op_app_single (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]) (b : Fin R × ℕ) :
    infiniteMatrixMulVec p Th (Pi.single b 1) = fun a => Th a b := by
  funext a
  unfold infiniteMatrixMulVec
  rw [tsum_eq_single b fun b' hb' => by rw [Pi.single_eq_of_ne hb', mul_zero]]
  rw [Pi.single_eq_same, mul_one]

theorem senOperatorDefect_e0 (hp3 : 3 ≤ p) (c : ℂ_[p]) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p])
    (j : Fin R) : senOperatorDefect p hp3 c Th (Pi.single (j, 0) 1) = 0 := by
  unfold senOperatorDefect
  rw [op_app_single, seqToPowerSeries_single, pow_zero, inv_one, seriesMonomial_zero_one]
  funext i
  simp only [logEulerDerivVec, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  have hS : (multFormalGroupFunctions p hp3).ds ((Pi.single j (1 : (rankOneBaseCp p).PS) : Fin R → (rankOneBaseCp p).PS) i) = 0 := by
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same]; exact (multFormalGroupFunctions p hp3).ds.map_one_eq_zero
    · rw [Pi.single_eq_of_ne h]; exact map_zero _
  rw [hS, mul_zero, zero_add]
  have hM : (columnSeriesMatrix p c Th).mulVec (Pi.single j 1) i = columnSeriesMatrix p c Th i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hM]
  exact sub_self _

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
