import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.LocalEntryBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem add_mem_VV (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (X Y : Blk (i + l) l → Ad k) (hX : X ∈ AdelicBlockBox S M) (hY : Y ∈ AdelicBlockBox S M) : X + Y ∈ AdelicBlockBox S M := by
  intro p v
  rw [Pi.add_apply, map_add]
  exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (hX p v) (hY p v))
theorem mem_mV (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (x : Blk (i + l) l → k) (h : x ∈ mV i l S M) : (fun p => algebraMap k (Ad k) (x p)) ∈ AdelicBlockBox S M := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => intro p v; simp only [Pi.zero_apply, map_zero, norm_zero]; split_ifs <;> positivity
  | add x y _ _ hx hy =>
    have := add_mem_VV hb S M _ _ hx hy
    convert this using 1
    ext p; simp
  | neg x _ hx => intro p v; simpa only [Pi.neg_apply, map_neg, norm_neg] using hx p v

theorem rep (hb : St_bas) (hsa : St_sa) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Blk (i + l) l → k, ∃ x : Blk (i + l) l → k,
    (fun p => algebraMap k (Ad k) (x p)) ∈ AdelicBlockBox S M ∧ ∀ p, ‖pinf (algebraMap k (Ad k) (ξ p + x p))‖ ≤ C := by
  obtain ⟨N, hN0, hN⟩ := (hb k).den (M⁻¹).val
  have hNv : ∀ v, ‖pv v (N : Ad k)‖ ≤ ‖pv v M.val‖ := by
    intro v
    have e : (N : Ad k) = (N : Ad k) * (M⁻¹).val * M.val := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [e, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hN v)
  obtain ⟨R, hR⟩ := (hsa k).2.2.1
  have hNk : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hex : ∀ t : k, ∃ μ : k, (∀ v, ‖pv v (algebraMap k (Ad k) μ)‖ ≤ 1) ∧ ‖pinf (algebraMap k (Ad k) μ) + pinf (algebraMap k (Ad k) t)‖ ≤ R := by
    intro t
    obtain ⟨μ, hμ, -⟩ := (hsa k).1 (infiniteInclusion (pinf (algebraMap k (Ad k) t)))
    have := hR hμ
    refine ⟨μ, fun v => ?_, ?_⟩
    · have h := this.2 v
      rwa [map_add, ((hb k).infiniteEmbeddingComponents _).2 v, add_zero] at h
    · have h := this.1
      rwa [map_add, ((hb k).infiniteEmbeddingComponents _).1] at h
  have hR0 : 0 ≤ R := by
    obtain ⟨μ, -, h⟩ := hex 0
    exact (norm_nonneg _).trans h
  refine ⟨‖(N : EE k)‖ * R, mul_nonneg (norm_nonneg _) hR0, fun ξ => ?_⟩
  choose μ h1 h2 using fun p => hex (ξ p / N)
  refine ⟨fun p => N * μ p, fun p v => ?_, fun p => ?_⟩
  · have : ‖pv v (algebraMap k (Ad k) (N * μ p))‖ ≤ ‖pv v (N : Ad k)‖ := by
      rw [map_mul, map_mul, norm_mul, map_natCast]
      exact mul_le_of_le_one_right (norm_nonneg _) (h1 p v)
    split_ifs
    · exact this.trans (hNv v)
    · exact (this.trans (hNv v)).trans (hM.2.1 v)
  · have e : ξ p + N * μ p = N * (μ p + ξ p / N) := by field_simp; ring
    rw [e, map_mul, map_mul, map_natCast, map_natCast, map_add, map_add]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h2 p) (norm_nonneg _))

theorem nm_uni_le_of_norm_le (C : ℝ) (hC : 0 ≤ C) (x : Blk n j → EE k) (h : ∀ p, ‖x p‖ ≤ C) : nm (uni x : GL (Fin n) (EE k)) ≤ 2 * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + n * C) := by
  have hb : ‖(blk x : Matrix (Fin n) (Fin n) (EE k))‖ ≤ n * C := by
    rw [Matrix.linfty_opNorm_def]
    have : (Finset.univ.sup fun a : Fin n => ∑ c, ‖(blk x : Matrix (Fin n) (Fin n) (EE k)) a c‖₊) ≤ (n : NNReal) * C.toNNReal := by
      refine Finset.sup_le fun a _ => ?_
      refine (Finset.sum_le_card_nsmul _ _ C.toNNReal fun c _ => ?_).trans (by simp)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC, coe_nnnorm]
      simp only [blk, of_apply]
      split_ifs
      · exact h _
      · simpa using hC
    have h2 := NNReal.coe_le_coe.2 this
    simpa [Real.coe_toNNReal _ hC] using h2
  have h1 : ‖(1 + blk x : Matrix (Fin n) (Fin n) (EE k))‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + n * C := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖(1 - blk x : Matrix (Fin n) (Fin n) (EE k))‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + n * C := (norm_sub_le _ _).trans (by linarith)
  show ‖(1 + blk x : Matrix (Fin n) (Fin n) (EE k))‖ + ‖(1 - blk x : Matrix (Fin n) (Fin n) (EE k))‖ ≤ _
  linarith

theorem height_blockUnipotent_le (hb : St_bas) (hl : AllIdeleLogNormProperties) (a : (Ad k)ˣ) (h0 : pinf a.val = 1) (h1 : ∀ v, 1 ≤ ‖pv v a.val‖) (C : ℝ) (hC : 0 ≤ C) (X : Blk n j → Ad k)
    (hX : ∀ v p, ‖pv v (X p)‖ ≤ ‖pv v a.val‖) (hi : ∀ p, ‖pinf (X p)‖ ≤ C) :
    hh (uni X : G k n) ≤ (1 + 2 * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + n * C)) * Real.exp (ln a) := by
  have e1 : glInfiniteComponent (uni X : G k n) = uni (pinf ∘ X) := map_uni _ _
  have e2 : ∀ v, gv v (uni X : G k n) = uni (pv v ∘ X) := fun v => map_uni _ _
  unfold hh
  rw [e1]
  refine mul_le_mul (by linarith [nm_uni_le_of_norm_le C hC (pinf ∘ X) hi]) ((lnF hb hl a h0 h1).2.2 _ (fun v => le_max_left _ _) fun v => ?_) ?_ (by positivity)
  · rw [e2]; exact szv_uni_le_of_norm_le v _ _ (h1 v) (hX v)
  · exact finprod_nonneg fun v => le_trans zero_le_one (le_max_left _ _)

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
