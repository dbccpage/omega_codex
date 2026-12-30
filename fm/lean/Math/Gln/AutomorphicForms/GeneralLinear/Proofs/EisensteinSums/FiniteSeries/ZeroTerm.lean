import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.UnipotentHeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem sup_lat (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (X : Blk (i + l) l → Ad k) (hX : X ∈ AdelicBlockBox S M) (h0 : ∀ p, pinf (X p) = 0) :
    pinf (sup 0 (uni X : G k (i + l))) = 0 ∧ ∀ v, ‖pv v (sup 0 (uni X : G k (i + l)))‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1 := by
  have hz : (pinf (0 : Ad k) = 0 ∧ ∀ v, ‖pv v (0 : Ad k)‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) :=
    ⟨map_zero _, fun v => by rw [map_zero, norm_zero]; split_ifs <;> positivity⟩
  have ha : ∀ x y : Ad k, (pinf x = 0 ∧ ∀ v, ‖pv v x‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) → (pinf y = 0 ∧ ∀ v, ‖pv v y‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) →
      (pinf (x + y) = 0 ∧ ∀ v, ‖pv v (x + y)‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) := by
    intro x y hx hy
    refine ⟨by rw [map_add, hx.1, hy.1, add_zero], fun v => ?_⟩
    rw [map_add]
    exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (hx.2 v) (hy.2 v))
  unfold sup
  refine Finset.sum_induction _ (fun x : Ad k => pinf x = 0 ∧ ∀ v, ‖pv v x‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) ha hz fun a _ => ?_
  refine Finset.sum_induction _ (fun x : Ad k => pinf x = 0 ∧ ∀ v, ‖pv v x‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) ha hz fun c _ => ?_
  split_ifs with h
  · have hne : a ≠ c := by rintro rfl; omega
    show pinf ((1 + blk X : Matrix _ _ (Ad k)) a c) = 0 ∧ ∀ v, ‖pv v ((1 + blk X : Matrix _ _ (Ad k)) a c)‖ ≤ _
    simp only [Matrix.add_apply, Matrix.one_apply, if_neg hne, zero_add, blk, of_apply]
    split_ifs with h2
    · exact ⟨h0 _, hX _⟩
    · exact hz
  · exact hz

theorem ln1 (hl : AllIdeleLogNormProperties) : lnd (1 : G k n) = 0 := by
  have := (hl k).mul 1 1
  rw [mul_one] at this
  show ln (GeneralLinearGroup.det (1 : G k n)) = 0
  rw [map_one]; linarith

theorem blockUnipotent_mem_maximalCompact₂ (hc : St_cmp) (v : Pl k) (x : Blk n j → v.adicCompletion k) (h : ∀ p, ‖x p‖ ≤ 1) : (uni x : GL (Fin n) _) ∈ KO v n := by
  rw [(hc k n).ko]
  have := szv_uni_le_of_norm_le v x 1 le_rfl h
  intro a c
  constructor
  · exact (norm_le_pi_norm (fun p : Fin n × Fin n => (uni x : GL (Fin n) (v.adicCompletion k)).val p.1 p.2) (a, c)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans this)
  · exact (norm_le_pi_norm (fun p : Fin n × Fin n => (uni x : GL (Fin n) (v.adicCompletion k)).inv p.1 p.2) (a, c)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans this)

theorem zero_term [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hF : BigCellSectionWellDefined) (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ)
    (E : EisensteinWhittakerCoefficientData c S M b W W') (x : Blk (i + l) l → k) (hx : (fun p => algebraMap k (Ad k) (x p)) ∈ AdelicBlockBox S M) : UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin x) = W 1 * W' 1 := by
  have hfV : fin x ∈ AdelicBlockBox S M := fun p v => by rw [placeComponent_finitePart hb]; exact hx p v
  have hle1 : ∀ p v, ‖pv v (algebraMap k (Ad k) (x p))‖ ≤ 1 := by
    intro p v
    refine (hx p v).trans ?_
    split_ifs
    · exact E.md.2.1 v
    · exact le_rfl
  have hps := E.psM _ (sup_lat hb S M _ hfV (pinf_fin_eq_zero hb x)).1 (sup_lat hb S M _ hfV (pinf_fin_eq_zero hb x)).2
  have ex1 : ∀ p, ∃ y : Ad k, pinf y = 0 ∧ ∀ v, pv v y = if v ∈ S then pv v (algebraMap k (Ad k) (x p)) else 0 := fun p =>
    (hb k).ex 0 _ (Filter.Eventually.of_forall fun v => by split_ifs; exacts [hle1 p v, by simp])
  have ex2 : ∀ p, ∃ y : Ad k, pinf y = 0 ∧ ∀ v, pv v y = if v ∈ S then 0 else pv v (algebraMap k (Ad k) (x p)) := fun p =>
    (hb k).ex 0 _ (Filter.Eventually.of_forall fun v => by split_ifs; exacts [by simp, hle1 p v])
  choose x1 a1 b1 using ex1
  choose x2 a2 b2 using ex2
  have hsum : fin x = x1 + x2 := by
    ext p
    refine (hb k).ext _ _ ?_ fun v => ?_
    · rw [pinf_fin_eq_zero hb, Pi.add_apply, map_add, a1, a2, add_zero]
    · rw [placeComponent_finitePart hb, Pi.add_apply, map_add, b1, b2]; split_ifs <;> simp
  let D : BigCellDecomposition₂ k i l := ⟨0, 1, 1, x1, uni x2⟩
  have hOk : D.IsAdaptedToPlaces S := by
    refine ⟨fun v hv p => by rw [b1, if_neg hv], ?_, fun v hv => ?_, fun v => ?_⟩
    · show GeneralLinearGroup.map pinf (uni x2) = 1
      rw [map_uni, show pinf ∘ x2 = 0 from funext a2, blockUnipotent_zero₆]
    · show GeneralLinearGroup.map (pv v) (uni x2) = 1
      rw [map_uni, show pv v ∘ x2 = 0 from funext fun p => by rw [Function.comp, b2, if_pos hv]; rfl, blockUnipotent_zero₆]
    · show GeneralLinearGroup.map (pv v) (uni x2) ∈ _
      rw [map_uni]
      refine blockUnipotent_mem_maximalCompact₂ hc v _ fun p => ?_
      rw [Function.comp, b2]; split_ifs; exacts [by simp, hle1 p v]
  have hel : D.el = wb i l * uni (fin x) * 1 := by
    show uni (0 : Blk (i + l) i → Ad k) * bl 1 1 * wb i l * uni x1 * uni x2 = _
    rw [blockUnipotent_zero₆, blockDiag_one_one, hsum, uni_add]; simp [mul_assoc]
  have hrho : rho S M b x1 = 1 := by
    unfold rho
    rw [if_pos, show (fun p => pinf (x1 p)) = 0 from funext a1, E.b0]
    intro v hv p
    rw [b1, if_pos hv]
    have := hx p v
    rwa [if_pos hv] at this
  unfold UnfoldedWhittakerIntegrand
  rw [hps, ← hel, hF k i l S M b W W' z E.toSecD D hOk]
  show exp (((l : ℂ) * lnd (1 : G k i) - i * lnd (1 : G k l)) / 2 - z * lnd (1 : G k l)) * W 1 * W' 1 * rho S M b x1 * _ = _
  rw [ln1 hl, ln1 hl, hrho]; simp

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
