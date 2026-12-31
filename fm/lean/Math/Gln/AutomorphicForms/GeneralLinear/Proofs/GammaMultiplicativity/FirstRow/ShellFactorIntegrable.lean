import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RestrictionType
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem det_bd (Bs : AdeleComponentProperties k) (X : Matrix (Fin n) (Fin n) (v.adicCompletion k)) {R : ℝ} (hR : 0 ≤ R) (h : ∀ a b, ‖X a b‖ ≤ R) : ‖X.det‖ ≤ R ^ n := by
  rw [Matrix.det_apply]
  refine GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_sum_le_adicCompletion₂ Bs v _ _ (pow_nonneg hR n) fun σ _ => ?_
  have h1 : ‖∏ i, X (σ i) i‖ ≤ R ^ n := by
    rw [norm_prod]
    calc ∏ i, ‖X (σ i) i‖ ≤ ∏ _i : Fin n, R := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = R ^ n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;> simpa using h1

theorem big (hq : 1 < q v) (B : ℝ) : ∃ N : ℕ, ∀ e : ℤ, e < -(N : ℤ) → B < q v ^ (-e) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B hq
  refine ⟨N, fun e he => hN.trans_le ?_⟩
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ hq.le (by omega)

theorem cut_lo (Bs : AdeleComponentProperties k) (hq : 1 < q v) (m : ℕ) {R : ℝ} (hR : 0 < R) : ∃ e₀ : ℤ, ∀ e < e₀, restrictToDetValuation e (TruncatedTraceCharacter₂ v m R) = 0 := by
  obtain ⟨N, hN⟩ := big (v := v) hq (R ^ m)
  refine ⟨-(N : ℤ), fun e he => funext fun x => ?_⟩
  unfold restrictToDetValuation TruncatedTraceCharacter₂
  split_ifs with h1 h2
  · exfalso
    have h3 := ((Bs.nrm v _).2.1 e).1 h1
    have h4 := det_bd Bs (of x) hR.le fun a b => ((norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)).trans h2
    have := hN e he
    linarith
  · rfl
  · rfl

theorem exists_lj_La_one (hb : St_bas) {i l : ℕ} (h : i + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {t₀ : v.adicCompletion k} (h0 : t₀ ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F 1) := by
  obtain ⟨t, t0, t1, hF'⟩ : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ HasLevelAlong v (MonoidHom.id _) t F := by
    by_cases hh : ‖t₀‖ ≤ 1
    · exact ⟨t₀, h0, hh, hF⟩
    · exact ⟨1, one_ne_zero, by simp, localLevel_mono₂ hF (by rw [norm_one]; linarith)⟩
  refine ⟨t, t0, fun κ hκ x => ?_⟩
  have h1 := hF' _ (lo_kl (hb k) h hκ t1) (lo h x)
  have h2 : nd κ = 1 := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_det_eq_one_of_mem_maximalCompact₆ hb v hκ.1
  simp only [MonoidHom.id_apply] at h1 ⊢
  show ((nd (x * κ) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h (x * κ) * 1) = ((nd x ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h x * 1)
  rw [lo_mul, mul_one, mul_one, h1, normDet_mul₃, h2, mul_one]

def aa (v : Pl k) (R : ℝ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (e₁ : ℤ) (τ : v.adicCompletion k) : ℂ :=
  if Valued.v τ = WithZero.exp (-e₁) then (if ‖τ‖ ≤ R then psi (ev v τ) else 0) * e0 v χ₀ τ else 0

theorem shellFactor_eq (R : ℝ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (e₁ : ℤ) (τ : v.adicCompletion k) :
    aa v R χ₀ e₁ τ = ex0 (fun g : GL (Fin 1) (v.adicCompletion k) => χ₀ (GeneralLinearGroup.det g)) (fun _ _ => τ) * restrictToDetValuation e₁ (TruncatedTraceCharacter₂ v 1 R) (fun _ _ => τ) := by
  have hd : (of (fun _ _ => τ : Mx 1 (v.adicCompletion k))).det = τ := by simp [Matrix.det_fin_one]
  have hn : ‖(fun _ _ => τ : Mx 1 (v.adicCompletion k))‖ = ‖τ‖ := by simp [pi_norm_const]
  have ht : (of (fun _ _ => τ : Mx 1 (v.adicCompletion k))).trace = τ := by simp [Matrix.trace_fin_one]
  unfold aa restrictToDetValuation TruncatedTraceCharacter₂ ex0 e0
  rw [hd, hn, ht]
  by_cases h0 : τ = 0
  · subst h0
    rw [if_neg (by rw [map_zero]; exact (WithZero.exp_ne_zero).symm), if_neg (by rw [map_zero]; exact (WithZero.exp_ne_zero).symm), mul_zero]
  · have hu : IsUnit (of (fun _ _ => τ : Mx 1 (v.adicCompletion k))) := by
      rw [Matrix.isUnit_iff_isUnit_det, hd]; exact isUnit_iff_ne_zero.2 h0
    rw [dif_neg h0, dif_pos hu]
    have : GeneralLinearGroup.det hu.unit = Units.mk0 τ h0 := Units.ext (by
      rw [GeneralLinearGroup.val_det_apply]; exact hd)
    beta_reduce
    rw [this]
    split_ifs <;> ring

theorem integrable_shellFactor (hlc : AdicCompletionProperMeasure) (hb : St_bas) (h4 : FirstRowIntegrandIntegrable) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t : v.adicCompletion k} (ht : t ≠ 0) {R : ℝ} (hR : 0 < R)
    {χ₀ : (v.adicCompletion k)ˣ → ℂ} (hmul : ∀ x y, χ₀ (x * y) = χ₀ x * χ₀ y) (hsm : ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ‖x.val‖ = 1 → χ₀ x = 1) (e₁ : ℤ) :
    Integrable (aa v R χ₀ e₁) μ := by
  have pr : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hl : HasLevelAlong v (MonoidHom.id _) t (fun g : GL (Fin 1) (v.adicCompletion k) => χ₀ (GeneralLinearGroup.det g)) := by
    intro κ hκ g
    simp only [MonoidHom.id_apply, map_mul, hmul]
    rw [hsm _ ?_ (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_det_eq_one_of_mem_maximalCompact₆ hb v hκ.1), mul_one]
    have := hκ.2 0 0
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
    simpa using this
  have h := h4 k v μ 1 t R e₁ _ ht hR hl
  have mp1 := (measurePreserving_funUnique (Measure.pi fun _ : Fin 1 => μ) (Fin 1)).symm
  have mp2 := (measurePreserving_funUnique μ (Fin 1)).symm
  have mp := mp1.comp mp2
  have h' := (mp.integrable_comp_of_integrable (by unfold muM at h; exact h))
  refine h'.congr (Filter.Eventually.of_forall fun τ => ?_)
  rw [shellFactor_eq]
  rfl

end GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
