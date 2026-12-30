import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GaussSum

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace NewformWhittakerFunction
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
open GeneralLinearForms.Proofs₂.MirabolicFactorization (localComponent_diagonalUnits diagonalUnits_mem_maximalCompact map_diagonalUnits₂ diagonalUnits_mul₇ diagonalUnits_one₃)
open GeneralLinearForms.RecurrencesAndSeparation (dc)

theorem norm_eq_norm_uniformizer_zpow_order (L : Loc F v) (t : (kv v)ˣ) : ‖t.val‖ = ‖(L.ϖ ^ od t.val).val‖ := by
  have N := (adelic_analysis_basis_statement k).nrm v
  have e : Valued.v t.val = Valued.v (L.ϖ ^ od t.val).val := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, L.unif, ← WithZero.exp_zsmul, od, smul_neg, neg_smul, neg_neg, smul_eq_mul, mul_one, WithZero.exp_log (by simp)]
  exact le_antisymm (((N _).2.2 _).1.2 e.le) (((N _).2.2 _).1.2 e.ge)

theorem unit (B : L.Base) {l φ} (hφ : Fix v l φ) (c : k) (s s' : Fin (m + 1) → (kv v)ˣ) (h : ∀ i, ‖(s i).val‖ = ‖(s' i).val‖) (h1 : s (Fin.last m) = s' (Fin.last m)) (g) :
    co c 0 φ (g * finitePlaceEmbedding v (dg s)) = co c 0 φ (g * finitePlaceEmbedding v (dg s')) := by
  have e : R v (dg (s / s')) φ = φ := funext <| (B.fix _ _).1 hφ _ (diagonalUnits_mem_maximalCompact (adelicAnalysis_aux_three_holds k _) v _ fun i => by simp [h i]) fun b => by
    by_cases hb : b = Fin.last m
    · simp [dg, hb, h1]
    · simp [dg, hb, Ne.symm hb]
  have := congrFun (B.whittaker_translate c (dg (s / s')) φ) (g * finitePlaceEmbedding v (dg s'))
  rw [e, R, mul_assoc, ← map_mul, ← diagonalUnits_mul₇, mul_div_cancel] at this
  exact this.symm

theorem shift (L : Loc F v) {φ : G k (m + 1) → ℂ} {D} (hc : InCuspidalClass F.f φ) (hD : IsDif D) : ∃ s : Fin (m + 1) → (kv v)ˣ, s (Fin.last m) = 1 ∧
    (∀ i, ‖(s i).val‖ = ‖pv v D.val‖ ^ (m - i.val)) ∧ ∀ y, gv v y = 1 → ∃ y', gv v y' = 1 ∧ ∀ x, co 1 0 φ (y * finitePlaceEmbedding v (dg s * x)) = co L.c 0 φ (y' * finitePlaceEmbedding v x) := by
  obtain ⟨h, -⟩ := hc
  have e := LocalZetaCharacterScaling.kernelContinuity_aux adelic_analysis_additive_character adelicAnalysis_average_holds reductionTheory_matrix_holds s_Rw_St_co1 k (m + 1) (Units.mk0 L.c L.un.1) φ h.cont (fun γ g _ => h.inv γ g) 0
  obtain ⟨γ, hγ⟩ : ∃ γ : G k (m + 1), γ = rat (dc (m + 1) (Units.mk0 L.c L.un.1)) := ⟨_, rfl⟩
  rw [← hγ, Units.val_mk0] at e
  have := congrArg (gv v) hγ
  rw [dc, rat, map_diagonalUnits₂, localComponent_diagonalUnits] at this
  refine ⟨?_, ?_, fun i => ?_, fun y hy => ⟨γ⁻¹ * y * finitePlaceEmbedding v (gv v γ), ?_, fun x => ?_⟩⟩
  rotate_right
  · rw [e, this, mul_assoc, mul_assoc, mul_inv_cancel_left, ← map_mul]
  · simp
  · simp [← L.un.2 D hD v (by simp)]
  · simp [hy, ((adelicAnalysis_aux_three_holds k _).jF v _).2.1]

theorem loc (B : L.Base) (hs : L.Simples) (hn : L.Values) (hg : L.Gauss) {φ : G k (m + 1) → ℂ} {D} (hc : InCuspidalClass F.f φ) (hf : Fix v L.a.toNat φ) (hD : IsDif D) :
    (∀ x, ∃ b : ℂ, ∀ y, gv v y = 1 → co 1 0 φ (y * finitePlaceEmbedding v x) = b * co 1 0 φ (y * finitePlaceEmbedding v (gv v (dg fun i => D ^ (m - i.val))))) ∧ schur L.β (0 : Fin (m + 1) → ℤ) = 1 ∧
    ∀ t : Fin (m + 1) → (Ad k)ˣ, t (Fin.last m) = 1 → ∀ y, gv v y = 1 → co 1 0 φ (y * finitePlaceEmbedding v (gv v (dg fun i => D ^ (m - i.val) * t i))) =
      schur L.β (fun i => od (pv v (t i).val)) / (√(q v) : ℂ) ^ twoRhoPairing (fun i => od (pv v (t i).val)) * co 1 0 φ (y * finitePlaceEmbedding v (gv v (dg fun i => D ^ (m - i.val)))) := by
  have h0 : φ ≠ 0 := hc.1.ne
  have hφ : L.New φ := ⟨Or.inr hc, hf⟩
  obtain ⟨s, s1, hs', sh⟩ := shift L hc hD
  have u0 := unit B hf 1 (fun i => Units.map (pv v).toMonoidHom (D ^ (m - i.val))) s (fun i => by simp [hs']) (by simp [s1])
  obtain ⟨y₀, b, g0, hb⟩ := (hs.2 _ (hg φ hφ h0).1).1
  replace hb := hb φ (B.local_span_stable φ hφ.1).1
  have d1 : ∀ n, (dg fun _ : Fin n => (1 : (kv v)ˣ)) = 1 := fun _ => diagonalUnits_one₃
  have w0 : co L.c 0 φ y₀ ≠ 0 := fun e => h0 <| hn.1 0 φ hφ.1 hf fun y x hy _ x0 x1 => by
    obtain rfl : x = 0 := funext fun i => le_antisymm (x1 i) (x0 i)
    rw [IwahoriForms.NormalizedWhittakerSequence, hb _ _ hy]
    simp [d1, e]
  have val := (hn.2 φ hφ h0).1
  simp only [localComponent_diagonalUnits, u0]
  refine ⟨fun x => ⟨co L.c 0 φ (y₀ * finitePlaceEmbedding v ((dg s)⁻¹ * x)) / co L.c 0 φ y₀, fun y hy => ?_⟩, ?_, fun t t1 y hy => ?_⟩
  · obtain ⟨y', hy', e⟩ := sh y hy
    have e1 := e 1
    rw [mul_one, hb _ _ hy', map_one, mul_one] at e1
    rw [e1, ← mul_inv_cancel_left (dg s) x, e, hb _ _ hy', inv_mul_cancel_left]
    field_simp
  · have := val y₀ 0 g0 rfl
    simpa [Loc.S, twoRhoPairing, d1, w0] using this.symm
  · obtain ⟨y', hy', e⟩ := sh y hy
    have e1 := e 1
    have o1 : od (pv v (t (Fin.last m)).val) = 0 := by simp [t1, od]
    have := val y' (fun i => od (pv v (t i).val)) hy' o1
    rw [mul_one, map_one, mul_one] at e1
    rw [e1, unit B hf 1 _ (s * fun i => L.ϖ ^ od (pv v (t i).val)) (fun i => ?_) (by simp [s1, t1, od]), diagonalUnits_mul₇, e, div_mul_eq_mul_div, ← this, Loc.S, ite_eq_left (Or.inl rfl), mul_div_cancel_left₀]
    · exact zpow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans B.q1)).ne')
    · have := norm_eq_norm_uniformizer_zpow_order L (Units.map (pv v).toMonoidHom (t i))
      simpa [hs'] using Or.inl this

end NewformWhittakerFunction
end GeneralLinearForms.Newforms
