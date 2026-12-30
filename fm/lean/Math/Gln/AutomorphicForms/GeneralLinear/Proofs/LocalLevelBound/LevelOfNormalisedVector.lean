import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOnSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundFirstStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound

variable {k : Type} [Field k] [NumberField k]

theorem integralOperator_cutoff_const_mul (v : Pl k) (μ : Measure (v.adicCompletion k)) {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (Φ : H → ℂ) (a : ℂ) (e : ℤ) (g : H) :
    LocalMatrixIntegral μ j (restrictToDetValuation e (fun x => a * Ψ x)) Φ g = a * LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g := by
  unfold LocalMatrixIntegral
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold restrictToDetValuation
  split_ifs <;> ring

theorem integralOperator_zero (v : Pl k) (μ : Measure (v.adicCompletion k)) {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H)
    (Φ : H → ℂ) : LocalMatrixIntegral μ j (0 : Mx n (v.adicCompletion k) → ℂ) Φ = 0 := by
  funext g
  unfold LocalMatrixIntegral
  simp

theorem inv_pow_inv_pow_div_eq_zpow (Q : ℝ) (hQ : Q ≠ 0) (m d N : ℕ) :
    (((Q⁻¹) ^ d)⁻¹) ^ (m + 1) / (Q⁻¹) ^ N = Q ^ (-(-((N : ℤ) + ((m : ℤ) + 1) * d))) := by
  have e : ((m : ℤ) + 1) * d = ((d * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [neg_neg, zpow_add₀ hQ, e, zpow_natCast, zpow_natCast, pow_mul]
  simp only [inv_pow, inv_inv, div_inv_eq_mul]
  ring

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.LevelIffLocalLevel → LocalLevelBound.St_pol → LocalLevelBound.St_k1 → LocalLevelBound.HeckeActionOnLevelVector → LocalLevelBound.LevelTestFunctionTransforms → LocalLevelBound.St_top → LocalLevelBound.St_drop → LocalLevelBound.St_one := by
  intro hB hq1 hclsp hcau hpi hlevj polarization_condition hk1 hhk hft htop hdrop k _ _ _ _ v μ _ m d c₀ ϖ h φ₀ h₀ φ M c hUn hϖ hChr hφ hM hSmp hGs Φ hΦ hΦ0 hNF
  have B := hB.bas k
  have hq : (2 : ℝ) ≤ q v := (hq1 k).1 v
  have q0 : q v ≠ 0 := by positivity
  have nϖ : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((B.nrm v ϖ.val).2.1 1).1 hϖ
    rwa [_root_.zpow_neg_one] at this
  have w1 : ‖ϖ.val‖ < 1 := by rw [nϖ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have w0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hCl := hclsp k _ φ Φ {v} hφ hΦ hΦ0
  have ex : ∃ N : ℕ, 1 ≤ N ∧ IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ := by
    obtain ⟨-, -, M', -, hLev⟩ := id hCl
    have hL : Lev {v} M' Φ := fun y g hy => hLev y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
    have hLj := (hlevj k v (m + 1) M' Φ).1 hL
    have s0 : pv v M'.val ≠ 0 := (Units.map (pv v).toMonoidHom M').ne_zero
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 s0) w1
    have t1 : ‖ϖ.val ^ (N0 + 1)‖ ≤ ‖ϖ.val‖ ^ N0 := by
      rw [norm_pow, pow_succ]
      exact mul_le_of_le_one_right (by positivity) w1.le
    refine ⟨N0 + 1, by omega, hk1 k v m c₀ ϖ _ h φ₀ h₀ Φ hUn hϖ ?_ hCl hNF ?_⟩
    · rw [norm_pow]; exact pow_lt_one₀ w0.le w1 (by omega)
    · exact fun κ hκ g => hLj κ ⟨hκ.1, fun a b => ((hκ.2 a b).trans t1).trans hN0.le⟩ g
  obtain ⟨hN1, hFx⟩ := Nat.find_spec ex
  have hmin := fun n (hn : n < Nat.find ex) => Nat.find_min ex hn
  generalize Nat.find ex = N at hN1 hFx hmin
  refine ⟨N, hN1, hFx, ?_⟩
  have t0 : ϖ.val ^ N ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have t1 : ‖ϖ.val ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ w0.le w1 (by omega)
  obtain ⟨V, V0, hV⟩ := hhk k v μ m c₀ ϖ _ h φ₀ h₀ Φ hUn hϖ t0 t1 hCl hNF hFx
  obtain ⟨-, hPL, ⟨κ, κ0, hFb⟩, hcut⟩ := hft k v μ m _ _ hChr t0 t1
  have key : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ (TruncatedCornerCharacter (m := m) v (ϖ.val ^ N) ‖(ϖ.val ^ d)⁻¹‖))) Φ g = if e = 0 then ((κ : ℂ) * V) * Φ g else 0 := by
    intro e g
    rw [hFb, integralOperator_cutoff_const_mul, hV]
    split_ifs <;> ring
  have kV : conj ((κ : ℂ) * V) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact mul_ne_zero (by exact_mod_cast κ0.ne') (by exact_mod_cast V0.ne')
  have P := fun ψ hψ => polarization_condition k v μ ⟨m + 1, h, φ₀, h₀⟩ c φ M _ hφ hM hSmp hGs _ hPL ψ hψ Φ hΦ key
  obtain ⟨ω, hω, hAu⟩ := hcau k _ φ {v} hφ
  have A := hAu Φ hΦ
  have Pi := hpi k (m + 1) ω Φ Φ Φ (Nat.succ_pos m) hω A A A
  have pp : TranslatedInnerProduct Φ Φ 1 ≠ 0 := fun h0 => hΦ0 (Pi.2.2.2.2.1 h0)
  have pz : TranslatedInnerProduct (0 : G k (m + 1) → ℂ) Φ 1 = 0 := by
    have := congrFun (Pi.2.1 (-1)) 1
    simpa using this
  have hval : Valued.v (((ϖ.val ^ d)⁻¹) ^ (m + 1) / ϖ.val ^ N) = WithZero.exp (-(-((N : ℤ) + ((m : ℤ) + 1) * d))) := by
    rw [(B.nrm v _).2.1, norm_div, norm_pow, norm_inv, norm_pow, norm_pow, nϖ]
    exact inv_pow_inv_pow_div_eq_zpow _ q0 m d N
  refine ⟨fun hc => ?_, fun e he => ?_⟩
  · have T := htop k v μ m _ _ _ h φ₀ h₀ Φ hChr t0 t1 hval hCl (fun ψ hψ => by
      obtain ⟨C, C0, hC⟩ := P ψ (GeneralLinearForms.Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem {v} φ Φ hΦ hψ)
      have := hC (-((N : ℤ) + ((m : ℤ) + 1) * d))
      rw [hc, mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left C0)
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ'] at T hFx
    obtain ⟨D1, D2⟩ := hdrop k v μ m (ϖ.val ^ N') _ ϖ _ (finitePlaceEmbedding v) Φ hChr hϖ (pow_ne_zero _ ϖ.ne_zero)
      (by rw [norm_pow]; exact pow_le_one₀ w0.le w1.le) hFx T
    rcases Nat.eq_zero_or_pos N' with rfl | hp
    · exact hΦ0 (D2 (by simp))
    · exact hmin N' (by omega) ⟨hp, D1⟩
  · obtain ⟨C, C0, hC⟩ := P Φ hΦ
    have := hC e
    rw [hcut e (by rw [hval]; exact WithZero.exp_lt_exp.2 (by omega)), integralOperator_zero, pz, mul_zero] at this
    have h2 := mul_eq_zero.1 this.symm
    exact (mul_eq_zero.1 (h2.resolve_right pp)).resolve_left kV

end GeneralLinearForms.Proofs₂.LocalLevelBoundFirstStep
