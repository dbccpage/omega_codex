import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.GindikinKarpelevichConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
section
open Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJac0
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (μ₀ : Measure 𝕜) [μ₀.IsAddHaarMeasure]

theorem rev_eq_iff (i j : Fin n) : j = i.rev ↔ i = j.rev :=
  ⟨fun h => by simp [h], fun h => by simp [h]⟩
theorem J_K : SymplecticTransfer.Jn n 𝕜 ∈ MaximalCompactGL 𝕜 n := mem_unitaryMaximalCompact.2 (by
  have : (SymplecticTransfer.Jn n 𝕜).valᴴ = (SymplecticTransfer.Jn n 𝕜).val := by
    ext i j
    simp only [conjTranspose_apply, SymplecticTransfer.Jn_val]
    by_cases h : j = i.rev
    · rw [if_pos h, if_pos ((rev_eq_iff _ _).1 h)]; simp
    · rw [if_neg h, if_neg (fun e => h ((rev_eq_iff _ _).2 e))]; simp
  rw [this, ← Units.val_mul, SymplecticTransfer.Jn_mul_self_eq_one]; rfl)
theorem mul_J (A : Matrix (Fin n) (Fin n) 𝕜) (r c : Fin n) : (A * (SymplecticTransfer.Jn n 𝕜).val) r c = A r c.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c.rev]
  · simp [SymplecticTransfer.Jn_val]
  · intro k _ h
    rw [SymplecticTransfer.Jn_val, if_neg (fun e => h (by simp [e])), mul_zero]
  · simp
theorem J_mul (A : Matrix (Fin n) (Fin n) 𝕜) (r c : Fin n) : ((SymplecticTransfer.Jn n 𝕜).val * A) r c = A r.rev c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r.rev]
  · simp [SymplecticTransfer.Jn_val]
  · intro k _ h
    rw [SymplecticTransfer.Jn_val, if_neg h, zero_mul]
  · simp
theorem sa_lt {ν : Fin n → ℝ} (h : StrictAnti ν) {a b : Fin n} (e : ν a < ν b) : b < a := by
  by_contra q
  exact absurd e (not_lt.2 (h.antitone (not_lt.1 q)))
def eT {ν : Fin n → ℝ} (h : StrictAnti ν) : AboveDiagonalIndex₃ n ≃ OppositeRadicalPosition₂ ν where
  toFun p := ⟨(p.1.1.rev, p.1.2.rev), h (Fin.rev_lt_rev.2 p.2)⟩
  invFun q := ⟨(q.1.1.rev, q.1.2.rev), Fin.rev_lt_rev.2 (sa_lt h q.2)⟩
  left_inv p := Subtype.ext (by simp)
  right_inv q := Subtype.ext (by simp)
theorem nQ_mul_Jn {ν : Fin n → ℝ} (h : StrictAnti ν) (Y : OppositeRadicalPosition₂ ν → 𝕜) :
    oppositeRadicalElement ν Y * SymplecticTransfer.Jn n 𝕜 = SymplecticTransfer.Jn n 𝕜 * uG (fun p => Y (eT h p)) := Units.ext (by
  rw [Units.val_mul, Units.val_mul, nQ_val_eq_one_add_nMQ h.antitone, unitriangularOf_val]
  ext r c
  rw [mul_J, J_mul, Matrix.add_apply, Matrix.add_apply]
  congr 1
  · simp only [Matrix.one_apply]
    by_cases q : r = c.rev
    · rw [if_pos q, if_pos (by simp [q])]
    · rw [if_neg q, if_neg (fun e => q (by simp [← e]))]
  · unfold nMQ sU
    by_cases q : r.rev < c
    · have q' : ν r < ν c.rev := h (by simpa using Fin.rev_lt_rev.2 (show c.rev.rev > r.rev by simpa using q))
      rw [dif_pos q', dif_pos q]
      congr 1
      exact Subtype.ext (by simp [eT])
    · have q' : ¬ ν r < ν c.rev := fun e => q (by
        have := sa_lt h e
        simpa using Fin.rev_lt_rev.2 this)
      rw [dif_neg q', dif_neg q])
theorem int_loc {ν : Fin n → ℝ} (h : StrictAnti ν) : Integrable (fun y : AboveDiagonalIndex₃ n → 𝕜 => ph ν (SymplecticTransfer.Jn n 𝕜 * uG y)) (pv μ₀) := by
  have T : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition₂ ν => 𝕜) (eT h)) (pv μ₀) (pv μ₀) :=
    measurePreserving_piCongrLeft (fun _ : OppositeRadicalPosition₂ ν => μ₀) (eT h)
  have I := (T.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (integrable_ph_nQ μ₀ n ν h.antitone)
  refine I.congr (.of_forall fun y => ?_)
  have e : (fun p => (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition₂ ν => 𝕜) (eT h)) y (eT h p)) = y := funext fun p => by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [Function.comp, nu]
  conv_rhs => rw [← e, ← nQ_mul_Jn h]
  rw [ph_mul_maximalCompact ext _ _ J_K]
def dg (t : Fin n → 𝕜) (ht : ∀ a, t a ≠ 0) : G 𝕜 n :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal t) (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => ht a)
theorem dg_val_eq_diagonal₂ (t : Fin n → 𝕜) (ht) : (dg t ht).val = diagonal t := rfl
theorem blockTriangular_dg (t : Fin n → 𝕜) (ht) : (dg t ht).val.BlockTriangular id := fun a b h => by
  rw [dg_val_eq_diagonal₂]
  exact diagonal_apply_ne _ (show b < a from h).ne'
theorem uG_mul_dg (t : Fin n → 𝕜) (ht) (y : AboveDiagonalIndex₃ n → 𝕜) :
    uG y * dg t ht = dg t ht * uG (fun p => (t p.1.1)⁻¹ * t p.1.2 * y p) := Units.ext (by
  ext r s
  rw [Units.val_mul, Units.val_mul, unitriangularOf_val, unitriangularOf_val, dg_val_eq_diagonal₂, mul_diagonal, diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply]
  rcases lt_trichotomy r s with h | h | h
  · simp only [h.ne, if_false, zero_add, sU, dif_pos h]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ht r), one_mul, mul_comm]
  · subst h
    simp [sU, mul_comm]
  · simp [h.ne', sU, not_lt.2 h.le])
theorem Jn_mul_dg (t : Fin n → 𝕜) (ht) (ht' : ∀ a : Fin n, t a.rev ≠ 0) :
    SymplecticTransfer.Jn n 𝕜 * dg t ht = dg (fun a => t a.rev) ht' * SymplecticTransfer.Jn n 𝕜 := Units.ext (by
  ext r c
  rw [Units.val_mul, Units.val_mul, J_mul, mul_J, dg_val_eq_diagonal₂, dg_val_eq_diagonal₂]
  by_cases q : r.rev = c
  · subst q
    simp
  · rw [diagonal_apply_ne _ q, diagonal_apply_ne _ (fun e => q (by simp [e]))])
theorem ph_dg_eq_prod_norm_rpow (ν : Fin n → ℝ) (t : Fin n → 𝕜) (ht) :
    ph ν (dg t ht) = ∏ a, ‖t a‖ ^ (dk 𝕜 * (ν a + (rhoB n a).re)) := by
  have := ph_blockTriangular_mul ext ν (blockTriangular_dg t ht) 1
  rw [mul_one, sphericalFunction_one ext, mul_one] at this
  rw [this]
  simp [dg_val_eq_diagonal₂]
theorem scale (hN : ∀ z : 𝕜, |Algebra.norm ℝ z| = ‖z‖ ^ dk 𝕜) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → 𝕜}
    (hc : ∀ p, c p ≠ 0) {F : (ι → 𝕜) → ℝ} (hF : Integrable F (pv μ₀)) :
    Integrable (fun y => F (c * y)) (pv μ₀) ∧
      ∫ y, F (c * y) ∂(pv μ₀) = (∏ p, ‖c p‖ ^ dk 𝕜)⁻¹ * ∫ y, F y ∂(pv μ₀) := by
  let A : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) := Matrix.toLin' (diagonal c)
  let L : (ι → 𝕜) →ₗ[ℝ] (ι → 𝕜) := A.restrictScalars ℝ
  have hL : ∀ y, L y = c * y := fun y => funext fun p => by
    show (Matrix.toLin' (diagonal c) y) p = _
    rw [Matrix.toLin'_apply, mulVec_diagonal]; rfl
  have hD : |LinearMap.det L| = ∏ p, ‖c p‖ ^ dk 𝕜 := by
    rw [show LinearMap.det L = Algebra.norm ℝ (LinearMap.det A) from LinearMap.det_restrictScalars,
      LinearMap.det_toLin', det_diagonal, hN, norm_prod, Finset.prod_pow]
  have pD : 0 < ∏ p, ‖c p‖ ^ dk 𝕜 := Finset.prod_pos fun p _ => pow_pos (norm_pos_iff.2 (hc p)) _
  have nz : LinearMap.det L ≠ 0 := fun e => by rw [e, abs_zero] at hD; exact pD.ne hD
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (pv μ₀) nz
  have mL : AEMeasurable L (pv μ₀) := L.continuous_of_finiteDimensional.measurable.aemeasurable
  have I1 : Integrable F (Measure.map L (pv μ₀)) := by
    rw [hm]; exact hF.smul_measure ENNReal.ofReal_ne_top
  constructor
  · have := (integrable_map_measure I1.aestronglyMeasurable mL).1 I1
    exact this.congr (.of_forall fun y => by simp only [Function.comp, hL])
  · have := integral_map mL I1.aestronglyMeasurable
    simp only [hL] at this
    rw [← this, hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hD]
    rfl
theorem sum_TI_sub_eq (L : Fin n → ℝ) :
    ∑ p : AboveDiagonalIndex₃ n, (L p.1.1 - L p.1.2) = ∑ a : Fin n, ((n : ℝ) - 1 - 2 * a.val) * L a := by
  have h1 : ∑ p : AboveDiagonalIndex₃ n, (L p.1.1 - L p.1.2) = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (L p.1 - L p.2) :=
    (Finset.sum_subtype _ (by simp) (fun p : Fin n × Fin n => L p.1 - L p.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  have e : ∀ a b : Fin n, (if a < b then L a - L b else 0) = (if a < b then L a else 0) - (if a < b then L b else 0) :=
    fun a b => by split_ifs <;> simp
  have c1 : ∀ a : Fin n, ∑ b, (if a < b then L a else 0) = ((n : ℝ) - 1 - a.val) * L a := fun a => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter fun b => a < b) = Finset.Ioi a := by ext; simp
    rw [this, Fin.card_Ioi]
    have := a.2
    have e : n - 1 - a.val + a.val + 1 = n := by omega
    have : ((n - 1 - a.val : ℕ) : ℝ) + a.val + 1 = n := by exact_mod_cast e
    linarith
  have c2 : ∀ b : Fin n, ∑ a : Fin n, (if a < b then L b else 0) = (b.val : ℝ) * L b := fun b => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter fun a => a < b) = Finset.Iio b := by ext; simp
    rw [this, Fin.card_Iio]
  simp only [e, Finset.sum_sub_distrib]
  simp only [c1]
  rw [Finset.sum_comm (f := fun a b : Fin n => if a < b then L b else 0)]
  simp only [c2]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring
theorem comb (d : ℕ) (σ : Fin n → ℝ) (x : Fin n → ℝ) (hx : ∀ a, 0 < x a) :
    (∏ a, x a.rev ^ ((d : ℝ) * (σ a + (rhoB n a).re))) * (∏ p : AboveDiagonalIndex₃ n, ((x p.1.1)⁻¹ * x p.1.2) ^ d)⁻¹ =
      ∏ a, x a ^ ((d : ℝ) * (σ a.rev + (rhoB n a).re)) := by
  obtain ⟨L, rfl⟩ : ∃ L : Fin n → ℝ, x = fun a => Real.exp (L a) :=
    ⟨fun a => Real.log (x a), funext fun a => (Real.exp_log (hx a)).symm⟩
  have r1 : ∀ a y, Real.exp (L a) ^ y = Real.exp (L a * y) := fun a y => (Real.exp_mul _ _).symm
  have r2 : ∀ p : AboveDiagonalIndex₃ n, ((Real.exp (L p.1.1))⁻¹ * Real.exp (L p.1.2)) ^ d = Real.exp (d * (L p.1.2 - L p.1.1)) := fun p => by
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
  simp only [r1, r2]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have e1 : ∑ a : Fin n, L a.rev * ((d : ℝ) * (σ a + (rhoB n a).re)) = ∑ a : Fin n, L a * ((d : ℝ) * (σ a.rev - (rhoB n a).re)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have := a.2
    rw [rho_re, rho_re, Fin.val_rev]
    have e : ((n - (a.val + 1) : ℕ) : ℝ) = n - (a.val + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]; ring
  have e2 := sum_TI_sub_eq L
  have e3 : ∑ p : AboveDiagonalIndex₃ n, (d : ℝ) * (L p.1.2 - L p.1.1) = -(d * ∑ a : Fin n, ((n : ℝ) - 1 - 2 * a.val) * L a) := by
    rw [← e2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1, e3, neg_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rho_re]; ring
def LocalUnipotentIntegral (σ : Fin n → ℝ) : ℝ := ∫ y : AboveDiagonalIndex₃ n → 𝕜, ph σ (SymplecticTransfer.Jn n 𝕜 * uG y) ∂(pv μ₀)
theorem tor (hN : ∀ z : 𝕜, |Algebra.norm ℝ z| = ‖z‖ ^ dk 𝕜) {σ : Fin n → ℝ} (h : StrictAnti σ) (t : Fin n → 𝕜) (ht) :
    Integrable (fun y : AboveDiagonalIndex₃ n → 𝕜 => ph σ (SymplecticTransfer.Jn n 𝕜 * uG y * dg t ht)) (pv μ₀) ∧
      ∫ y : AboveDiagonalIndex₃ n → 𝕜, ph σ (SymplecticTransfer.Jn n 𝕜 * uG y * dg t ht) ∂(pv μ₀) = ph (fun a => σ a.rev) (dg t ht) * LocalUnipotentIntegral μ₀ σ := by
  let c : AboveDiagonalIndex₃ n → 𝕜 := fun p => (t p.1.1)⁻¹ * t p.1.2
  have hc : ∀ p, c p ≠ 0 := fun p => mul_ne_zero (inv_ne_zero (ht _)) (ht _)
  have ht' : ∀ a : Fin n, t a.rev ≠ 0 := fun a => ht _
  let A : ℝ := ∏ a, ‖t a.rev‖ ^ (dk 𝕜 * (σ a + (rhoB n a).re))
  have e : ∀ y : AboveDiagonalIndex₃ n → 𝕜, ph σ (SymplecticTransfer.Jn n 𝕜 * uG y * dg t ht) = A * ph σ (SymplecticTransfer.Jn n 𝕜 * uG (c * y)) := fun y => by
    have : SymplecticTransfer.Jn n 𝕜 * uG y * dg t ht = dg (fun a => t a.rev) ht' * (SymplecticTransfer.Jn n 𝕜 * uG (c * y)) := by
      rw [mul_assoc, uG_mul_dg, ← mul_assoc, Jn_mul_dg t ht ht', mul_assoc]; rfl
    rw [this, ph_blockTriangular_mul ext σ (blockTriangular_dg _ ht')]
    simp [dg_val_eq_diagonal₂, A]
  obtain ⟨i1, i2⟩ := scale μ₀ hN hc (int_loc μ₀ h)
  refine ⟨(i1.const_mul A).congr (.of_forall fun y => (e y).symm), ?_⟩
  simp only [e]
  rw [integral_const_mul, i2, ph_dg_eq_prod_norm_rpow, ← mul_assoc, ← comb (dk 𝕜) σ (fun a => ‖t a‖) (fun a => norm_pos_iff.2 (ht a))]
  congr 2
  refine congrArg Inv.inv (Finset.prod_congr rfl fun p _ => ?_)
  simp [c]
end UnitaryWhittaker.AJac0
end
end
section
open Matrix Finset MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJac0
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (μ₀ : Measure 𝕜) [μ₀.IsAddHaarMeasure]

theorem ph_le_sum_vertices (x : G 𝕜 n) {ε : ℝ} {σ σ₀ : Fin n → ℝ} (hσ : ∀ i, |σ i - σ₀ i| ≤ ε) :
    ph σ x ≤ ∑ s : Fin n → Bool, ph (fun i => σ₀ i + if s i then ε else -ε) x := by
  have e : ∑ s : Fin n → Bool, ph (fun i => σ₀ i + if s i then ε else -ε) x =
      ∏ a, ∑ b : Bool, dI x a ^ (dk 𝕜 * ((σ₀ a + if b then ε else -ε) + (rhoB n a).re)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [e, ph]
  refine Finset.prod_le_prod₀ (fun a _ => (Real.rpow_pos_of_pos (B.iwasawaDiag_pos x a) _).le) fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have d0 := B.iwasawaDiag_pos x a
  have hk : (0 : ℝ) ≤ dk 𝕜 := Nat.cast_nonneg _
  have hb := abs_le.1 (hσ a)
  have p1 := (Real.rpow_pos_of_pos d0 (dk 𝕜 * ((σ₀ a + ε) + (rhoB n a).re))).le
  have p2 := (Real.rpow_pos_of_pos d0 (dk 𝕜 * ((σ₀ a + -ε) + (rhoB n a).re))).le
  rcases le_total 1 (dI x a) with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_le h1
      (mul_le_mul_of_nonneg_left (show σ a + (rhoB n a).re ≤ (σ₀ a + ε) + (rhoB n a).re by linarith [hb.2]) hk)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge d0 h1
      (mul_le_mul_of_nonneg_left (show (σ₀ a + -ε) + (rhoB n a).re ≤ σ a + (rhoB n a).re by linarith [hb.1]) hk)
    linarith
theorem near {σ₀ : Fin n → ℝ} (h : StrictAnti σ₀) : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ σ : Fin n → ℝ,
    (∀ i, |σ i - σ₀ i| ≤ ε) → StrictAnti σ ∧ LocalUnipotentIntegral μ₀ σ ≤ C := by
  have ev : ∀ᶠ σ : Fin n → ℝ in 𝓝 σ₀, ∀ i j : Fin n, i < j → σ j < σ i := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases q : i < j
    · have : ∀ᶠ σ : Fin n → ℝ in 𝓝 σ₀, σ j < σ i := (isOpen_lt (continuous_apply j) (continuous_apply i)).mem_nhds (h q)
      exact this.mono fun σ hσ _ => hσ
    · exact .of_forall fun σ e => absurd e q
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have close : ∀ σ : Fin n → ℝ, (∀ i, |σ i - σ₀ i| ≤ δ / 2) → StrictAnti σ := fun σ hσ i j hij =>
    hδ ((dist_pi_lt_iff d0).2 fun i => by rw [Real.dist_eq]; linarith [hσ i]) i j hij
  have cv : ∀ s : Fin n → Bool, StrictAnti fun i => σ₀ i + if s i then δ / 2 else -(δ / 2) := fun s => close _ fun i => by
    simp only [add_sub_cancel_left]
    split_ifs <;> simp [abs_of_pos (half_pos d0)]
  refine ⟨δ / 2, half_pos d0, ∑ s : Fin n → Bool, LocalUnipotentIntegral μ₀ (fun i => σ₀ i + if s i then δ / 2 else -(δ / 2)), fun σ hσ => ⟨close σ hσ, ?_⟩⟩
  unfold LocalUnipotentIntegral
  rw [← integral_finsetSum _ fun s _ => int_loc μ₀ (cv s)]
  exact integral_mono (int_loc μ₀ (close σ hσ)) (integrable_finsetSum _ fun s _ => int_loc μ₀ (cv s)) fun y => ph_le_sum_vertices _ hσ
theorem Ik_nonneg (σ : Fin n → ℝ) : 0 ≤ LocalUnipotentIntegral μ₀ σ := integral_nonneg fun y => (sphericalFunction_pos _ _).le
theorem split_b {b : G 𝕜 n} (hb : b.val.BlockTriangular id) :
    ∃ (u : G 𝕜 n) (t : Fin n → 𝕜) (ht : ∀ a, t a ≠ 0), UniT u ∧ b = u * dg t ht := by
  have ht : ∀ a, b.val a a ≠ 0 := tri_ne hb
  have hi : ∀ a, (b.val a a)⁻¹ ≠ 0 := fun a => inv_ne_zero (ht a)
  have e : dg (fun a => (b.val a a)⁻¹) hi * dg (fun a => b.val a a) ht = 1 := Units.ext (by
    rw [Units.val_mul, dg_val_eq_diagonal₂, dg_val_eq_diagonal₂, diagonal_mul_diagonal]
    simp [ht, Matrix.diagonal_one])
  refine ⟨b * dg (fun a => (b.val a a)⁻¹) hi, _, ht, fun i j hij => ?_, by rw [mul_assoc, e, mul_one]⟩
  rw [Units.val_mul, dg_val_eq_diagonal₂, mul_diagonal]
  rcases hij.lt_or_eq with h | h
  · rw [Matrix.one_apply_ne h.ne', hb h, zero_mul]
  · subst h
    simp [ht]
theorem ldec (x : G 𝕜 n) : ∃ (u : G 𝕜 n) (t : Fin n → 𝕜) (ht : ∀ a, t a ≠ 0) (k : G 𝕜 n),
    UniT u ∧ k ∈ MaximalCompactGL 𝕜 n ∧ x = u * dg t ht * k := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ x
  obtain ⟨u, t, ht, hu, rfl⟩ := split_b hb
  exact ⟨u, t, ht, k, hu, hk, rfl⟩
theorem ph_unipotent_mul (ν : Fin n → ℝ) {u : G 𝕜 n} (hu : UniT u) (x : G 𝕜 n) : ph ν (u * x) = ph ν x := by
  have hb : u.val.BlockTriangular id := fun a b h => by
    have h' : b < a := h
    rw [hu a b h'.le, Matrix.one_apply_ne h'.ne']
  rw [ph_blockTriangular_mul ext ν hb]
  have : ∀ a, u.val a a = 1 := fun a => by rw [hu a a le_rfl, Matrix.one_apply_eq]
  simp [this]
theorem hNR : ∀ z : ℝ, |Algebra.norm ℝ z| = ‖z‖ ^ dk ℝ := fun z => by
  rw [Algebra.norm_self]
  simp [dk]
theorem hNC : ∀ z : ℂ, |Algebra.norm ℝ z| = ‖z‖ ^ dk ℂ := fun z => by
  have : dk ℂ = 2 := Complex.finrank_real_complex
  rw [this, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]
end UnitaryWhittaker.AJac0
end
end
