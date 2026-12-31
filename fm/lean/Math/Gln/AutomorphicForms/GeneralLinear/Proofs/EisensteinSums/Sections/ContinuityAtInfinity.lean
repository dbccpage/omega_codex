import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.DataAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.BlockBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.IntegrandBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (sub_le)
open GeneralLinearForms.GodementJacquet.AdelicHeight (row_le op_le)
open GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay (continuous_logNormDet₄)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

def toU {n : ℕ} (A : Matrix (Fin n) (Fin n) (EE k)) : GL (Fin n) (EE k) := if h : IsUnit A then h.unit else 1
theorem toUnit_val_archimedean {n : ℕ} (u : GL (Fin n) (EE k)) : toU u.val = u := by
  unfold toU; rw [dif_pos u.isUnit]; exact Units.ext (IsUnit.unit_spec _)
theorem continuousAt_toUnit_archimedean {n : ℕ} (u : GL (Fin n) (EE k)) : ContinuousAt (toU (k := k) (n := n)) u.val := by
  have : (toU (k := k) (n := n)) ∘ Units.val = id := funext toUnit_val_archimedean
  exact ((Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) (EE k))).continuousAt_iff (g := toU) (x := u)).1 (by rw [this]; exact continuousAt_id)
theorem mulAt {X : Type} [TopologicalSpace X] {a b c : ℕ} {f : X → Matrix (Fin a) (Fin b) (EE k)} {g : X → Matrix (Fin b) (Fin c) (EE k)} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x :=
  ContinuousAt.comp (f := fun y => (f y, g y)) (g := fun p : Matrix (Fin a) (Fin b) (EE k) × Matrix (Fin b) (Fin c) (EE k) => p.1 * p.2) (continuous_fst.matrix_mul continuous_snd).continuousAt (hf.prodMk hg)
theorem mx_xm_cancel {R : Type} [CommRing R] (x : Blk (i + l) l → R) : mx (xm x) = x := eq_of_xm_eq (xm_mx_cancel _)
theorem continuous_matrixToBlock : Continuous (mx : Matrix (Fin l) (Fin i) (EE k) → Blk (i + l) l → EE k) :=
  continuous_pi fun q => continuous_id.matrix_elem _ _

def ArchimedeanSectionValue (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (D : BigCellDecomposition₂ k i l) (q : GL (Fin i) (EE k) × GL (Fin l) (EE k) × (Blk (i + l) l → EE k)) : ℂ :=
  exp (((l : ℂ) * lnd (D.a * jE q.1) - i * lnd (D.d * jE q.2.1)) / 2 - z * lnd (D.d * jE q.2.1)) * Φ (D.a * jE q.1) * Φ' (D.d * jE q.2.1) *
      ((if ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ then b q.2.2 else 0 : ℝ) : ℂ)
theorem continuous_archimedeanSectionValue (hc : St_cmp) (hl : AllIdeleLogNormProperties) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (D : BigCellDecomposition₂ k i l) : Continuous (ArchimedeanSectionValue S M b Φ Φ' z D) := by
  unfold ArchimedeanSectionValue
  have c1 : Continuous fun q : GL (Fin i) (EE k) × GL (Fin l) (EE k) × (Blk (i + l) l → EE k) => D.a * jE q.1 := continuous_const.mul ((hc k i).cont.2.1.comp continuous_fst)
  have c2 : Continuous fun q : GL (Fin i) (EE k) × GL (Fin l) (EE k) × (Blk (i + l) l → EE k) => D.d * jE q.2.1 := continuous_const.mul ((hc k l).cont.2.1.comp (continuous_fst.comp continuous_snd))
  have l1 := Complex.continuous_ofReal.comp ((continuous_logNormDet₄ (hl k)).comp c1)
  have l2 := Complex.continuous_ofReal.comp ((continuous_logNormDet₄ (hl k)).comp c2)
  refine (((Complex.continuous_exp.comp ((((continuous_const.mul l1).sub (continuous_const.mul l2)).div_const _).sub (continuous_const.mul l2))).mul (hS.cont.1.comp c1)).mul (hS.cont.2.1.comp c2)).mul (Complex.continuous_ofReal.comp ?_)
  split_ifs
  · exact hS.cont.2.2.comp (continuous_snd.comp continuous_snd)
  · exact continuous_const

theorem cont_y (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (D : BigCellDecomposition₂ k i l) (oD : D.IsAdaptedToPlaces S) :
    Continuous fun y : GL (Fin (i + l)) (EE k) => sec S M b Φ Φ' z (D.el * jE y) := by
  obtain ⟨m, hm⟩ : ∃ m : GL (Fin (i + l)) (EE k) → GL (Fin (i + l)) (EE k), ∀ y, m y = wb i l * uni (pinf ∘ D.x) * y := ⟨_, fun _ => rfl⟩
  have cm : Continuous m := by
    have : m = fun y => wb i l * uni (pinf ∘ D.x) * y := funext hm
    rw [this]; exact continuous_const.mul continuous_id
  have cv : Continuous fun y => (m y).val := Units.continuous_val.comp cm
  have cC : Continuous fun y => mC (m y).val := cv.matrix_submatrix _ _
  have cD : Continuous fun y => lowerRightSubmatrix (m y).val := cv.matrix_submatrix _ _
  have cA : Continuous fun y => mA (m y).val := cv.matrix_submatrix _ _
  have cB : Continuous fun y => mB (m y).val := cv.matrix_submatrix _ _
  have form : ∀ y, IsUnit (mC (m y).val) → ∃ (a' : GL (Fin i) (EE k)) (d' : GL (Fin l) (EE k)) (x' : Blk (i + l) l → EE k) (u' : Blk (i + l) i → EE k), m y = uni u' * bl a' d' * wb i l * uni x' ∧
      a'.val = mB (m y).val - mA (m y).val * (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val) ∧ d'.val = mC (m y).val ∧ x' = mx (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val) ∧
      sec S M b Φ Φ' z (D.el * jE y) = ArchimedeanSectionValue S M b Φ Φ' z D (a', d', x') := by
    intro y hy
    obtain ⟨u', a', d', x', e⟩ := (cell_iff (m y)).2 hy
    obtain ⟨h1, h2, h3⟩ := cell_data (m y) u' a' d' x' e
    have h4 : Ring.inverse (mC (m y).val) = d'.inv := by rw [← h1]; exact Ring.inverse_unit d'
    refine ⟨a', d', x', u', e, by rw [h4]; exact h3, h1, by rw [h4, ← h2, mx_xm_cancel], ?_⟩
    exact at_y hb hc hF S M b Φ Φ' z hS D oD y u' a' d' x' (by rw [← hm]; exact e)
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases h0 : IsUnit (mC (m y₀).val)
  · obtain ⟨a₀, d₀, x₀, u₀, _, ha, hd, _, _⟩ := form y₀ h0
    have cI : ContinuousAt (fun y => Ring.inverse (mC (m y).val)) y₀ := by
      have := NormedRing.inverse_continuousAt d₀
      rw [hd] at this
      exact ContinuousAt.comp (f := fun y => mC (m y).val) this cC.continuousAt
    have cX : ContinuousAt (fun y => Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val) y₀ := mulAt cI cD.continuousAt
    have c1 : ContinuousAt (fun y => toU (mB (m y).val - mA (m y).val * (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val))) y₀ := by
      have := continuousAt_toUnit_archimedean a₀
      rw [ha] at this
      exact ContinuousAt.comp (f := fun y => mB (m y).val - mA (m y).val * (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val)) this (cB.continuousAt.sub (mulAt cA.continuousAt cX))
    have c2 : ContinuousAt (fun y => toU (mC (m y).val)) y₀ := by
      have := continuousAt_toUnit_archimedean d₀
      rw [hd] at this
      exact ContinuousAt.comp (f := fun y => mC (m y).val) this cC.continuousAt
    have c3 : ContinuousAt (fun y => (mx (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val) : Blk (i + l) l → EE k)) y₀ := continuous_matrixToBlock.continuousAt.comp cX
    have cc : ContinuousAt (fun y => ArchimedeanSectionValue S M b Φ Φ' z D (toU (mB (m y).val - mA (m y).val * (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val)), toU (mC (m y).val), mx (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val))) y₀ :=
      (continuous_archimedeanSectionValue hc hl S M b Φ Φ' z hS D).continuousAt.comp (c1.prodMk (c2.prodMk c3))
    refine cc.congr ?_
    have ho : {y | IsUnit (mC (m y).val)} ∈ 𝓝 y₀ := (Units.isOpen.preimage cC).mem_nhds h0
    filter_upwards [ho] with y hy
    obtain ⟨a', d', x', _, _, ha', hd', hx', e⟩ := form y hy
    have e1 : toU (mB (m y).val - mA (m y).val * (Ring.inverse (mC (m y).val) * lowerRightSubmatrix (m y).val)) = a' := by rw [← ha', toUnit_val_archimedean]
    have e2 : toU (mC (m y).val) = d' := by rw [← hd', toUnit_val_archimedean]
    rw [e, e1, e2, ← hx']
  · obtain ⟨ρ₀, hρ₀⟩ := isBounded_iff_forall_norm_le.1 hS.cpt.isCompact.isBounded
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = i * max ρ₀ 0 := ⟨_, rfl⟩
    have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have cN : Continuous fun y => ((m y)⁻¹).val := Units.continuous_val.comp cm.inv
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (‖((m y₀)⁻¹).val‖ + 1) * (1 + ρ) := ⟨_, rfl⟩
    have K0 : 0 < K := by rw [hK]; positivity
    have hV : {y | ‖((m y)⁻¹).val‖ < ‖((m y₀)⁻¹).val‖ + 1 ∧ ‖mC (m y).val - mC (m y₀).val‖ * K < 1} ∈ 𝓝 y₀ := by
      refine ((isOpen_lt cN.norm continuous_const).inter (isOpen_lt ((cC.sub continuous_const).norm.mul continuous_const) continuous_const)).mem_nhds ⟨by simp, by simp⟩
    have zero : ∀ y ∈ {y | ‖((m y)⁻¹).val‖ < ‖((m y₀)⁻¹).val‖ + 1 ∧ ‖mC (m y).val - mC (m y₀).val‖ * K < 1}, sec S M b Φ Φ' z (D.el * jE y) = 0 := by
      intro y hy
      by_contra hne
      have hD : ∃ D'' : BigCellDecomposition₂ k i l, D''.IsAdaptedToPlaces S ∧ D''.el = D.el * jE y := by
        by_contra hcn
        exact hne (by unfold sec; rw [dif_neg hcn])
      obtain ⟨D'', o'', e''⟩ := hD
      have hu : IsUnit (mC (m y).val) := by rw [hm]; exact in_cell hc S D D'' oD o'' y e''
      obtain ⟨a', d', x', u', e, _, _, _, ev⟩ := form y hu
      have hb' : b x' ≠ 0 := by
        intro h00
        apply hne
        rw [ev]; unfold ArchimedeanSectionValue
        simp only
        split_ifs <;> simp [h00]
      have hx : ‖x'‖ ≤ max ρ₀ 0 := (hρ₀ _ (subset_tsupport _ hb')).trans (le_max_left _ _)
      have hxm : ‖xm x'‖ ≤ ρ := by
        rw [hρ]
        refine op_le _ _ (by positivity) fun r => ?_
        calc ∑ s, ‖xm x' r s‖ ≤ ∑ _s : Fin i, max ρ₀ 0 := Finset.sum_le_sum fun s _ => (norm_le_pi_norm x' _).trans hx
          _ = i * max ρ₀ 0 := by simp
      have ci := c_inv (m y) u' a' d' x' e
      have ir : Function.Injective (finSumFinEquiv ∘ Sum.inr : Fin l → Fin (i + l)) := finSumFinEquiv.injective.comp Sum.inr_injective
      have z1 : ‖n12 ((m y)⁻¹).val + xm x' * rightSummandSubmatrix ((m y)⁻¹).val‖ ≤ K := by
        have q1 : ‖n12 ((m y)⁻¹).val‖ ≤ ‖((m y)⁻¹).val‖ := sub_le _ _ _ ir
        have q2 : ‖rightSummandSubmatrix ((m y)⁻¹).val‖ ≤ ‖((m y)⁻¹).val‖ := sub_le _ _ _ ir
        have q3 := Matrix.linfty_opNorm_mul (xm x') (rightSummandSubmatrix ((m y)⁻¹).val)
        have q4 : ‖xm x'‖ * ‖rightSummandSubmatrix ((m y)⁻¹).val‖ ≤ ρ * ‖((m y)⁻¹).val‖ := mul_le_mul hxm q2 (norm_nonneg _) ρ0
        have q5 := hy.1
        rw [hK]
        calc _ ≤ ‖((m y)⁻¹).val‖ + ρ * ‖((m y)⁻¹).val‖ := (norm_add_le _ _).trans (add_le_add q1 (q3.trans q4))
          _ = ‖((m y)⁻¹).val‖ * (1 + ρ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right q5.le (by positivity)
      have z2 : mC (m y₀).val * (n12 ((m y)⁻¹).val + xm x' * rightSummandSubmatrix ((m y)⁻¹).val) = 1 - (mC (m y).val - mC (m y₀).val) * (n12 ((m y)⁻¹).val + xm x' * rightSummandSubmatrix ((m y)⁻¹).val) := by
        rw [Matrix.sub_mul, ci]; abel
      have z3 : ‖(mC (m y).val - mC (m y₀).val) * (n12 ((m y)⁻¹).val + xm x' * rightSummandSubmatrix ((m y)⁻¹).val)‖ < 1 :=
        lt_of_le_of_lt ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left z1 (norm_nonneg _))) hy.2
      have z4 : IsUnit (mC (m y₀).val * (n12 ((m y)⁻¹).val + xm x' * rightSummandSubmatrix ((m y)⁻¹).val)) := by rw [z2]; exact isUnit_one_sub_of_norm_lt_one z3
      rw [Matrix.isUnit_iff_isUnit_det, det_mul] at z4
      exact h0 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left z4))
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hV] with y hy
    exact (zero y hy).symm

end GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
