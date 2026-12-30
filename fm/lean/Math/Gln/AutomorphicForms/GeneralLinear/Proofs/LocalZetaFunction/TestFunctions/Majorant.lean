import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.BallTransform

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem nov (B : AdeleComponentProperties k) (v : Pl k) (κ : ℂ) (L D a : (Ad k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ) : Nov v (Th' v κ L D a b') := by
  intro x x' h1 h2
  unfold Th'
  have e1 : Cv v L D a x ↔ Cv v L D a x' := by
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun i => ?_
    rw [map_mul, map_add, h2 u hu i, ← map_add, ← map_mul]
  have e2 : finitePartAway v (x ⬝ᵥ MatrixZetaIntegrals.vec 1) = finitePartAway v (x' ⬝ᵥ MatrixZetaIntegrals.vec 1) := by
    refine B.ext _ _ ?_ fun u => ?_
    · simp [finitePartAway, pinf_fn_eq_zero B, (B.ev v _).1]
    · by_cases hu : u = v
      · subst hu; simp [finitePartAway, component_finitePart B, (B.ev u _).2.1]
      · simp only [finitePartAway, map_sub, component_finitePart B, (B.ev v _).2.2 u hu, dotProduct, map_sum, map_mul, h2 u hu]
  simp only [e1, e2, h1]

theorem meas [AdeleTopologyProperties k] (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (κ : ℂ) (L D a : (Ad k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ) (hb' : Continuous b') :
    Measurable (Th' v κ L D a b') := by
  have c1 := B.cont.1
  have c2 := B.cont.2.1
  have c3 := (B.cont.2.2 v).1
  have c4 := (B.cont.2.2 v).2
  have c5 := (hp k).2.2.1
  refine Measurable.ite ?_ ?_ measurable_const
  · apply IsClosed.measurableSet
    simp only [Cv, Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
    have c6 := (B.cont.2.2 u).1
    exact isClosed_le (c6.comp (continuous_const.mul ((continuous_apply i).add continuous_const))).norm continuous_const
  · apply Continuous.measurable
    have h1 : Continuous fun y : Fin (n * n) → Ad k => y ⬝ᵥ MatrixZetaIntegrals.vec 1 := continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
    have h2 : Continuous fun s : Ad k => finitePartAway v s := (continuous_id.sub (c2.comp c1)).sub (c4.comp c3)
    have h3 : Continuous fun y : Fin (n * n) → Ad k => pinf ∘ y := continuous_pi fun i => c1.comp (continuous_apply i)
    exact (continuous_const.mul (continuous_conj.comp (c5.comp (h2.comp h1)))).mul (hb'.comp h3)

theorem not_congruent_one_of_det_eq_zero (B : AdeleComponentProperties k) (u : Pl k) (L : (Ad k)ˣ) (hL : ‖pv u L.val‖ < 1) (x : Matrix (Fin n) (Fin n) (Ad k)) (h0 : pv u x.det = 0)
    (hI : ∀ i, ‖pv u (MatrixZetaIntegrals.vec x i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u L.val‖) : False := by
  have : (x.map (pv u)).det ≠ 0 := det_ne (um B u) _ 1 fun i j => by
    have h := hI (finProdFinEquiv (i, j))
    rw [vec_pair, vec_pair] at h
    rw [map_apply, one_mul, ← component_one_entry, ← map_sub, norm_one]
    exact h.trans_lt hL
  apply this
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h0

theorem not_congruent_neg_scalar_of_det_eq_zero (B : AdeleComponentProperties k) (v : Pl k) (N a D : (Ad k)ˣ) (ha : ‖pv v a.val‖ * ‖pv v N.val‖ ^ 2 = 1)
    (hN : ‖pv v N.val‖ * ‖pv v D.val‖ < 1) (x : Matrix (Fin n) (Fin n) (Ad k)) (h0 : pv v x.det = 0)
    (hI : ∀ i, ‖pv v ((N * D⁻¹).val * (MatrixZetaIntegrals.vec x i + a.val * MatrixZetaIntegrals.vec 1 i))‖ ≤ 1) : False := by
  have : (x.map (pv v)).det ≠ 0 := det_ne (um B v) _ (-pv v a.val) fun i j => by
    have h := hI (finProdFinEquiv (i, j))
    rw [vec_pair, vec_pair, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul, (norm_component_idele_pos_and_inv v D).2] at h
    rw [map_apply, ← component_one_entry, neg_mul, sub_neg_eq_add, ← map_mul, ← map_add, norm_neg]
    have p := (norm_component_idele_pos_and_inv v N).1
    have d := (norm_component_idele_pos_and_inv v D).1
    set t := ‖pv v (x i j + a.val * (1 : Matrix (Fin n) (Fin n) (Ad k)) i j)‖
    have h1 : ‖pv v N.val‖ * t ≤ ‖pv v D.val‖ := by
      have : ‖pv v N.val‖ * (‖pv v D.val‖)⁻¹ * t = (‖pv v N.val‖ * t) / ‖pv v D.val‖ := by field_simp
      rw [this, div_le_one d] at h; exact h
    have h2 : t * ‖pv v N.val‖ ^ 2 < ‖pv v a.val‖ * ‖pv v N.val‖ ^ 2 := by
      rw [ha]
      calc t * ‖pv v N.val‖ ^ 2 = ‖pv v N.val‖ * (‖pv v N.val‖ * t) := by ring
        _ ≤ ‖pv v N.val‖ * ‖pv v D.val‖ := mul_le_mul_of_nonneg_left h1 p.le
        _ < 1 := hN
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  apply this
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h0

theorem maj (c : (Ad k)ˣ) (P : ℕ) (x : Fin (n * n) → Ad k) (t C : ℝ) (hI : ∀ i, IsIntegralAdele₂ (c.val * x i))
    (h : t * (1 + ‖pinf ∘ x‖) ^ (P * (n * n)) ≤ C) (ht : 0 ≤ t) : t ≤ C * ∏ i, gz P c (x i) := by
  have := dec (P := P) (pinf ∘ x) ‖pinf ∘ x‖ t C (fun i => norm_le_pi_norm _ i) h ht
  refine this.trans (le_of_eq ?_)
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gz, if_pos (hI i)]; rfl

theorem norm_testFunction_le_majorant (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (T : Finset (Pl k)) (L a c : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (hL : IsIntegralAdele₂ L.val) (hc : IsModulus₂ {v} c)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (C1 C2 : ℝ) (P : ℕ) (h1 : ∀ w, ‖Ψ w‖ ≤ C1) (h2 : ∀ w, Ψ w ≠ 0 → ∀ a b, ‖pv v c.val * w a b‖ ≤ 1)
    (hb : ∀ u, 0 ≤ b u) (hC2 : ∀ u, b u * (1 + ‖u‖) ^ (P * (n * n)) ≤ C2) (x : Fin (n * n) → Ad k) :
    ‖gluing₂ v Ψ (ThV v T L a b) x‖ ≤ C1 * C2 * ∏ i, gz P c (x i) := by
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0)
  have hC2' : 0 ≤ C2 := le_trans (by have := hb 0; positivity) (hC2 0)
  have hg : 0 ≤ ∏ i, gz P c (x i) := Finset.prod_nonneg fun i _ => zero_le_decayFunction _ _ _
  unfold gluing₂ ThV
  by_cases hΨ : Ψ (mv v x) = 0
  · rw [hΨ, zero_mul, norm_zero]; positivity
  split_ifs with hx
  · rw [norm_mul, norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one, mul_assoc]
    refine mul_le_mul (h1 _) ?_ (norm_nonneg _) hC1
    rw [Complex.norm_real, Real.norm_of_nonneg (hb _)]
    refine maj c P x _ C2 (fun i u => ?_) (hC2 _) (hb _)
    by_cases hu : u = v
    · subst hu; rw [map_mul, ← mv_i]; exact h2 _ hΨ _ _
    · rw [map_mul, norm_mul, hc.2.2 u (by simpa using hu), one_mul]
      have : pv u (x i) = pv u (x i - MatrixZetaIntegrals.vec 1 i) + pv u (MatrixZetaIntegrals.vec 1 i) := by rw [← map_add, sub_add_cancel]
      rw [this]
      exact (um B u _ _).trans (max_le ((hx u hu i).trans (hL u)) (integralAdele_one_entry (k := k) i.divNat i.modNat u))
  · rw [mul_zero, norm_zero]; positivity

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
