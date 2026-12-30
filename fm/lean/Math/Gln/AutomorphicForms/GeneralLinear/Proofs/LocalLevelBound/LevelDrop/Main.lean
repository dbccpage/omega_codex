import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.LevelDrop.RowIndicator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelDrop
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr norm_matrixPairing_le RightMulMatrix₂ matrixPairing_add pr_add_right₃ triv int_right)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem TB_E1_eq_of_symm (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) : RightMulMatrix₂ A E1 = of.symm A := by
  simp [RightMulMatrix₂, E1_of]

theorem E1_le : ‖LastRowAsColumn (E1 : Mx (m + 1) (v.adicCompletion k))‖ ≤ 1 :=
  (norm_RR_le_norm _).trans ((nle _ zero_le_one).2 fun a b => by unfold E1; split_ifs <;> simp)

theorem chr_eta {δ t : v.adicCompletion k} (hChr : Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖δ‖) (ht0 : t ≠ 0) :
    Chr (fun z : v.adicCompletion k => conj (psi (ev v (δ / t * z)))) ‖t‖ := by
  have tp : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have nn : ∀ z : v.adicCompletion k, ‖δ / t * z‖ = ‖δ‖ * ‖z‖ / ‖t‖ := fun z => by rw [norm_mul, norm_div]; ring
  refine ⟨tp, fun x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := hChr.add (δ / t * x) (δ / t * y)
    simp only [mul_add, this, map_mul]
  · have := hChr.one (δ / t * x) (by
      rw [nn, div_le_iff₀ tp]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    simp only [this, map_one]
  · obtain ⟨y, hy, hne⟩ := hChr.non (δ / t * x) (by
      rw [nn, lt_div_iff₀ tp]
      exact mul_lt_mul_of_pos_left hx hChr.pos)
    refine ⟨y, hy, fun h => hne ?_⟩
    rw [← mul_assoc] at h
    have := congrArg conj h
    simpa using this

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalLevelBound.St_drop := by
  intro hb q1 _ lcF lcF2 lin k _ _ v μ _ m t' δ ϖ H _ j Φ hChr hϖ ht'0 ht'1 hFx hTop
  have Bs := hb k
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hL : Lc μ (KO v) (TsF _) := lcF2 k v μ inferInstance
  obtain ⟨t, ht⟩ : ∃ t, t = ϖ.val * t' := ⟨_, rfl⟩
  rw [← ht] at hFx hTop
  have hϖn : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((Bs.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  have hϖ1 : ‖ϖ.val‖ < 1 := by
    rw [hϖn]; exact inv_lt_one_of_one_lt₀ (by linarith [(q1 k).1 v])
  have ht0 : t ≠ 0 := ht ▸ mul_ne_zero ϖ.ne_zero ht'0
  have htn : ‖t‖ = ‖ϖ.val‖ * ‖t'‖ := by rw [ht, norm_mul]
  have ht1 : ‖t‖ < 1 := by
    rw [htn]; nlinarith [norm_nonneg ϖ.val, norm_nonneg t']
  have hdisc : ∀ x : v.adicCompletion k, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ.val‖ := by
    intro x hx
    rw [((Bs.nrm v x).2.2 ϖ.val).1, hϖ]
    apply GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.le_exp_neg_one
    by_contra h
    push Not at h
    have := ((Bs.nrm v 1).2.2 x).1.2 (by simpa using h)
    rw [norm_one] at this
    linarith
  have hη := chr_eta hChr ht0
  have hper : ∀ g x z, ‖z‖ ≤ ‖t‖ → eK (fun y => Φ (g * j y⁻¹)) (x + z) = eK (fun y => Φ (g * j y⁻¹)) x := by
    intro g x z hz
    refine eK_add_eq_of_norm_le Bs ht1 _ (fun κ hκ hr y => ?_) hz
    have := hFx κ hκ hr (g * j (κ * y)⁻¹)
    rw [← this, mul_assoc, ← map_mul]
    congr 3
    group
  have hsup : ∀ g x, eK (fun y => Φ (g * j y⁻¹)) x ≠ 0 → ‖x‖ ≤ 1 := by
    intro g x hx
    obtain ⟨y, hy, e⟩ := exists_mem_of_extendFromIntegralGL_ne_zero Bs _ hx
    exact norm_le_one_of_eq_integralGL Bs hy e
  have hT : ∀ g (Ξ : Mx (m + 1) (v.adicCompletion k)), ‖Ξ‖ ≤ 1 → (∃ a, ‖Ξ a (Fin.last m)‖ = 1) →
      ∫ x, eK (fun y => Φ (g * j y⁻¹)) x * conj (psi (ev v (δ / t * pr Ξ (LastRowAsColumn x)))) ∂muM μ (m + 1) (m + 1) = 0 := by
    rintro g Ξ h1 ⟨i, hi⟩
    obtain ⟨κ, hκ, hcol⟩ := prim Bs (fun a => Ξ a (Fin.last m)) (fun a => (nle Ξ zero_le_one).1 h1 a _) i hi
    have hdet := ((hL.cpt (m + 1)).2 κ hκ).2.1
    have top : ∫ x, eK (fun y => conj (psi (ev v (δ / t * y.val (Fin.last m) (Fin.last m)))) * Φ (g * j κ * j y⁻¹)) x ∂muM μ (m + 1) (m + 1) = 0 := hTop (g * j κ)
    rw [← top, ← int_right lin hL κ hdet (eK fun y => conj (psi (ev v (δ / t * y.val (Fin.last m) (Fin.last m)))) * Φ (g * j κ * j y⁻¹))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [eK_TB_eq_comp_mul_right _ hκ]
    by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
    · obtain ⟨y, hy, hx⟩ := h
      rw [extendFromIntegralGL_apply_of_mem _ hy hx, extendFromIntegralGL_apply_of_mem _ hy hx]
      have e1 : (y * κ).val (Fin.last m) (Fin.last m) = pr Ξ (LastRowAsColumn x) := by
        rw [pr_RR_eq_mul_last_last, hx, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [hcol]; rfl
      have e2 : g * j κ * j (y * κ)⁻¹ = g * j y⁻¹ := by
        rw [mul_assoc, ← map_mul]
        congr 2
        group
      rw [e1, e2, mul_comm]
    · push Not at h
      rw [extendFromIntegralGL_eq_zero _ h, extendFromIntegralGL_eq_zero _ h, zero_mul]
  have step : ∀ g (w : Mx (m + 1) (v.adicCompletion k)), ‖LastRowAsColumn w‖ ≤ 1 → Row v t' w →
      ∫ x, eK (fun y => Φ (g * j y⁻¹)) x * ir t E1 x ∂muM μ (m + 1) (m + 1) = ∫ x, eK (fun y => Φ (g * j y⁻¹)) x * ir t w x ∂muM μ (m + 1) (m + 1) := by
    intro g w hw hr
    refine avg μ Bs hη ht0 ht1 _ (hper g) (hsup g) (LastRowAsColumn E1) (LastRowAsColumn w) E1_le hw (hT g) ?_
    intro Ξ h1 hs
    have e : -LastRowAsColumn E1 = -LastRowAsColumn w + LastRowAsColumn (w - E1) := by rw [RR_sub_eq_sub]; abel
    have hb2 : ‖pr Ξ (LastRowAsColumn (w - E1))‖ ≤ ‖t‖ := by
      have := mul_le Bs (of (w - E1)) (of Ξ) (Fin.last m) (Fin.last m) (norm_nonneg t') (norm_nonneg ϖ.val)
        (fun i => by simpa [E1, eq_comm] using hr i) (fun i => hdisc _ (hs i))
      rw [pr_RR_eq_mul_last_last, htn, mul_comm]; exact this
    rw [e, pr_add_right₃, hη.add, hη.one _ hb2, mul_one]
  have hW := W_ne (m := m) Bs μ ht0 ht1
  have lhs : ∀ g, ∫ x, eK (fun y => Φ (g * j y⁻¹)) x * ir t E1 x ∂muM μ (m + 1) (m + 1) = Φ g * ∫ x, eK (fun _ => 1) x * ir t E1 x ∂muM μ (m + 1) (m + 1) := by
    intro g
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
    · obtain ⟨y, hy, hx⟩ := h
      rw [extendFromIntegralGL_apply_of_mem _ hy hx, extendFromIntegralGL_apply_of_mem _ hy hx]
      unfold ir
      split_ifs with hrow
      · have r : Row v t y.val := by rw [← hx]; exact (row_iff t x).2 hrow
        have := hFx y hy r (g * j y⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        rw [← this]; ring
      · simp
    · push Not at h
      rw [extendFromIntegralGL_eq_zero _ h, extendFromIntegralGL_eq_zero _ h]; simp
  have rhs : ∀ g, ∀ κ ∈ KO v (m + 1), ∫ x, eK (fun y => Φ (g * j y⁻¹)) x * ir t (RightMulMatrix₂ κ.val E1) x ∂muM μ (m + 1) (m + 1) =
      Φ (g * j κ⁻¹) * ∫ x, eK (fun _ => 1) x * ir t E1 x ∂muM μ (m + 1) (m + 1) := by
    intro g κ hκ
    have hdet := ((hL.cpt (m + 1)).2 κ hκ).2.1
    rw [← lhs, ← int_right lin hL κ hdet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [ir_TB_TB_of_mem_KO Bs hκ, eK_TB_eq_comp_mul_right _ hκ]
    have : (fun y => Φ (g * j (y * κ)⁻¹)) = fun y => Φ (g * j κ⁻¹ * j y⁻¹) := funext fun y => by
      rw [_root_.mul_inv_rev, map_mul, mul_assoc]
    rw [this]
  refine ⟨fun κ hκ hr g => ?_, fun h1 => ?_⟩
  · have s := step (g * j κ) (RightMulMatrix₂ κ.val E1) ((row_mul Bs hκ E1 zero_le_one).2 E1_le) (by rw [TB_E1_eq_of_symm]; exact hr)
    rw [lhs, rhs _ κ hκ] at s
    have := mul_right_cancel₀ hW s
    rw [this, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · funext g
    have s := step g 0 ((norm_RR_le_norm 0).trans (by simp)) (fun b => by
      rw [h1]
      simp only [Pi.zero_apply, zero_sub, norm_neg]
      split_ifs <;> simp)
    rw [lhs] at s
    simp only [eK_mul_ir_zero_eq_zero Bs ht1, integral_zero] at s
    exact (mul_eq_zero.1 s).resolve_right hW

end GeneralLinearForms.Proofs₂.LocalLevelDrop
