import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.Averaging

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Da_apply_self Da_apply_of_ne)

theorem UL_ite_of_UL {E : Type} [NormedAddCommGroup E] {θ : E → ℂ} (hθ : IsUniformlyLocallyConstantBounded θ) (P : E → Prop) {δ' : ℝ} (δ'0 : 0 < δ') (hP : ∀ x x', dist x x' < δ' → P x → P x') :
    IsUniformlyLocallyConstantBounded (fun d => if P d then θ d else 0) := by
  obtain ⟨⟨δ, δ0, h1⟩, R, R0, h2⟩ := hθ
  refine ⟨⟨min δ δ', lt_min δ0 δ'0, fun x x' h => ?_⟩, R, R0, fun x hx => h2 x fun e => hx (by simp [e])⟩
  show (if P x then θ x else 0) = if P x' then θ x' else 0
  by_cases p : P x
  · rw [if_pos p, if_pos (hP x x' (h.trans_le (min_le_right _ _)) p), h1 x x' (h.trans_le (min_le_left _ _))]
  · rw [if_neg p, if_neg fun p' => p (hP x' x (by rw [dist_comm]; exact h.trans_le (min_le_right _ _)) p')]

theorem ball_of {μ : Measure (v.adicCompletion k)} {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) {c : ℝ} {a b : v.adicCompletion k} (h : ‖a - b‖ < c) (ha : ‖a‖ ≤ c) : ‖b‖ ≤ c := by
  have := hc.um (b - a) a
  rw [sub_add_cancel, norm_sub_rev] at this
  exact this.trans (max_le h.le ha)

theorem co_dist (x x' : Fin n → v.adicCompletion k) (i : Fin n) : ‖x i - x' i‖ ≤ dist x x' := by
  rw [← dist_eq_norm]; exact dist_le_pi_dist x x' i

noncomputable def th2 (θ : (Fin n → v.adicCompletion k) → ℂ) (i0 : Fin n) (d : Fin n → v.adicCompletion k) : ℂ := if ‖d i0‖ = 1 then θ (Function.update d i0 0) else 0
noncomputable def f2 (θ : (Fin n → v.adicCompletion k) → ℂ) (i0 : Fin n) (c : ℝ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) (d : Fin n → v.adicCompletion k) : ℂ :=
  dL Λ d * (if ‖d i0‖ ≤ c then θ d else 0) * fac s d

theorem shellSum_auxiliary_lemma [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) {θ : (Fin n → v.adicCompletion k) → ℂ} (hθ : IsUniformlyLocallyConstantBounded θ) (i0 : Fin n) : IsUniformlyLocallyConstantBounded (th2 θ i0) := by
  obtain ⟨⟨δ, δ0, h1⟩, R, R0, h2⟩ := hθ
  have key : ∀ x x' : Fin n → v.adicCompletion k, dist x x' < min δ 1 → ‖x i0‖ = 1 → ‖x' i0‖ = 1 := fun x x' h p => by
    rw [← p]
    refine norm_eq_of_norm_sub_lt₅ hc ?_
    rw [p, norm_sub_rev]
    exact (co_dist x x' i0).trans_lt (h.trans_le (min_le_right _ _))
  refine ⟨⟨min δ 1, lt_min δ0 one_pos, fun x x' h => ?_⟩, max 1 R, le_max_of_le_left zero_le_one, fun x hx => ?_⟩
  · unfold th2
    by_cases p : ‖x i0‖ = 1
    · rw [if_pos p, if_pos (key x x' h p)]
      refine h1 _ _ ((dist_pi_lt_iff δ0).2 fun b => ?_)
      by_cases e : b = i0
      · subst e; simpa using δ0
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact (dist_le_pi_dist x x' b).trans_lt (h.trans_le (min_le_left _ _))
    · rw [if_neg p, if_neg fun p' => p (key x' x (by rw [dist_comm]; exact h) p')]
  · unfold th2 at hx
    by_cases p : ‖x i0‖ = 1
    · rw [if_pos p] at hx
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun b => ?_
      by_cases e : b = i0
      · subst e; rw [p]; exact le_max_left _ _
      · have := norm_le_pi_norm (Function.update x i0 0) b
        rw [Function.update_of_ne e] at this
        exact (this.trans (h2 _ hx)).trans (le_max_right _ _)
    · rw [if_neg p] at hx; exact absurd rfl hx

theorem norm_a {μ : Measure (v.adicCompletion k)} {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (J : ℤ) : ‖(ϖ ^ J).val‖ = q v ^ (-J) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, hc.pi, _root_.inv_zpow']

theorem shell [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [SigmaFinite μ] {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (hq : 1 < q v)
    {i0 : Fin n} (h0 : i0.val = 0) {θ : (Fin n → v.adicCompletion k) → ℂ} {δ : ℝ} (h1 : ∀ x x', dist x x' < δ → θ x = θ x') {e : ℤ} (he : q v ^ (-e) < δ)
    (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) (j : ℕ) :
    ∫ d in {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))}, f2 θ i0 (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ) =
      ((‖(ϖ ^ (e + j)).val‖ : ℂ) * exp ((s - (n + 1) / 2) * Real.log ‖(ϖ ^ (e + j)).val‖)) *
        ∫ d, dL (fun y => Λ (blockScalarDiagonal 1 (ϖ ^ (e + j)) * y)) d * th2 θ i0 d * fac s d ∂(Measure.pi fun _ => μ) := by
  have ha := norm_a hc (e + j)
  have q0 : 0 < q v := by linarith
  have δ0 : 0 < δ := (zpow_pos q0 _).trans he
  have hle : q v ^ (-(e + j)) ≤ q v ^ (-e) := zpow_le_zpow_right₀ hq.le (by omega)
  have a0 : ‖(ϖ ^ (e + j)).val‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero _)
  have hm : MeasurableSet {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator hm]
  have h := int_D hc i0 (Units.ne_zero (ϖ ^ (e + j))) (Set.indicator {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} (f2 θ i0 (q v ^ (-e)) Λ s))
  have h' : ∫ d, Set.indicator {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} (f2 θ i0 (q v ^ (-e)) Λ s) d ∂(Measure.pi fun _ => μ) =
      (‖(ϖ ^ (e + j)).val‖ : ℂ) * ∫ b, Set.indicator {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} (f2 θ i0 (q v ^ (-e)) Λ s) (ScaleCoordinate i0 (ϖ ^ (e + j)).val b) ∂(Measure.pi fun _ => μ) := by
    rw [h]; push_cast; rw [mul_inv_cancel_left₀ (by exact_mod_cast a0)]
  rw [h', mul_assoc]
  congr 1
  rw [← integral_const_mul (L := ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  show Set.indicator _ _ _ = _ * _
  by_cases p : ‖d i0‖ = 1
  · have mem : ‖ScaleCoordinate i0 (ϖ ^ (e + j)).val d i0‖ = q v ^ (-(e + j)) := by rw [Da_apply_self, norm_mul, p, mul_one, ha]
    have d0 : d i0 ≠ 0 := by intro z; rw [z, norm_zero] at p; exact zero_ne_one p
    rw [Set.indicator_of_mem (show ScaleCoordinate i0 (ϖ ^ (e + j)).val d ∈ {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} from mem)]
    unfold f2 th2
    rw [if_pos (mem.le.trans hle), if_pos p, dL_Da_eq_dL_translate_dia Λ h0, factor_scale_coordinate s h0 (Units.ne_zero _) d0, h1 (ScaleCoordinate i0 (ϖ ^ (e + j)).val d) (Function.update d i0 0) ((dist_pi_lt_iff δ0).2 fun b => ?_)]
    · ring
    · by_cases eb : b = i0
      · subst eb
        rw [Function.update_self, dist_zero_right, mem]; exact hle.trans_lt he
      · rw [Function.update_of_ne eb, Da_apply_of_ne eb, dist_self]; exact δ0
  · have nm : ScaleCoordinate i0 (ϖ ^ (e + j)).val d ∉ {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))} := fun m => p (by
      have m' : ‖ScaleCoordinate i0 (ϖ ^ (e + j)).val d i0‖ = q v ^ (-(e + j)) := m
      rw [Da_apply_self, norm_mul, ← ha] at m'
      exact (mul_eq_left₀ a0).1 m')
    rw [Set.indicator_of_notMem nm]
    unfold th2
    rw [if_neg p]; simp

theorem tail_sum [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [SigmaFinite μ] {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (hq : 1 < q v)
    (i0 : Fin n) (θ : (Fin n → v.adicCompletion k) → ℂ) (e : ℤ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) (hi : Integrable (f2 θ i0 (q v ^ (-e)) Λ s) (Measure.pi fun _ => μ)) :
    HasSum (fun j : ℕ => ∫ d in {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))}, f2 θ i0 (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ))
      (∫ d, f2 θ i0 (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ)) := by
  have q0 : 0 < q v := by linarith
  have h := hasSum_integral_iUnion (μ := Measure.pi fun _ : Fin n => μ) (f := f2 θ i0 (q v ^ (-e)) Λ s) (s := fun j : ℕ => {d : Fin n → v.adicCompletion k | ‖d i0‖ = q v ^ (-(e + j))})
    (fun j => (isClosed_eq (by fun_prop) continuous_const).measurableSet)
    (fun j j' hne => Set.disjoint_left.2 fun d (a : ‖d i0‖ = _) (a' : ‖d i0‖ = _) => hne (by
      have := zpow_right_injective₀ q0 hq.ne' (a.symm.trans a')
      omega)) hi.integrableOn
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  intro d hd
  unfold f2
  by_cases z : d i0 = 0
  · have : dL Λ d = 0 := dif_neg fun h => h i0 z
    rw [this]; simp
  by_cases c : ‖d i0‖ ≤ q v ^ (-e)
  · exfalso
    obtain ⟨m, hm⟩ := hc.disc _ z
    rw [_root_.inv_zpow'] at hm
    rw [hm, zpow_le_zpow_iff_right₀ hq] at c
    refine hd (Set.mem_iUnion.2 ⟨(m - e).toNat, ?_⟩)
    show ‖d i0‖ = _
    rw [hm]; congr 1
    have : ((m - e).toNat : ℤ) = m - e := Int.toNat_of_nonneg (by omega)
    omega
  · rw [if_neg c]; simp

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
