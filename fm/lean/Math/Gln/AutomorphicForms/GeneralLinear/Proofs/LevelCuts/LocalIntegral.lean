import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.LevelAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutLocalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.Proofs₂.ConverseTestMeasure
open GeneralLinearForms.EigenvectorFromZeros (uh)

theorem main : ConverseTheoremPreliminaries.St_base → LevelCuts.St_cut → LevelCuts.CharacterMeanOperatorExists → LevelCuts.St_muD → LevelCuts.St_muW → LevelCuts.St_muZ → LevelCuts.CongruenceGroupCharacterData → LevelCuts.UnipotentTranslateOperatorAtPlace → LevelCuts.St_sup → LevelCuts.St_mu := by
  intro hb hcut hA hD hW hZ hY h0 hsup k _ _ _ _ A S M hgA hq hUn m N a χ hDp hle hpar
  have hmat := hb.mat
  have hc : AdelicGLComponentProperties k m := hb.cmp k m
  obtain ⟨u₀, hu⟩ := hq.1
  obtain ⟨μ₀, s0, lev0, ne0, z0⟩ := h0 k A S M hgA hq hUn m u₀ hu
  have h5 : 5 ^ m ≠ 0 := by positivity
  have leN : ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖ := fun v => (hle v).trans (pow_le hq.2.1.2.1 h5 v)
  have qN : IsModulusBelowDifferent S N := level_condition_of_norm_le hq hDp.md leN
  obtain ⟨X, hX, mx⟩ := hY k m S N a χ hDp qN hpar
  have q2 : IsModulusBelowDifferent S (N ^ 2) := level_condition_of_norm_le qN (isModulus_pow_of_isModulus hDp.md 2) (pow_le hDp.md.2.1 two_ne_zero)
  have q3 : IsModulusBelowDifferent S ((N ^ 2) ^ 5 ^ m) := level_condition_of_norm_le q2 (isModulus_pow_of_isModulus q2.2.1 _) (pow_le q2.2.1.2.1 h5)
  obtain ⟨μc, U, _, cut⟩ := hcut k m S (N ^ 2) q2
  obtain ⟨μX, mean⟩ := hA k m S N X _ (N ^ 2) μc _ U mx cut
  have e1 : ∀ φ : G k (m + 1) → ℂ, act (cv (cv μX μc) μ₀) φ = act μX (act μc (act μ₀ φ)) := fun φ => by rw [act_convolution, act_convolution]
  have sX : ∀ y ∈ μX.support, IsTrivialOffPlaces S y ∧ IsUnipotentFromRow m y ∧ ∀ v, gv v y ∈ KO v (m + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl, _⟩ := mean.1 y hy
    refine ⟨supportedOn_blockEmbed hmat (mx.on x hx), qs_uh_of_mat hmat x, fun v => ?_⟩
    have e : gv v (uh x) = up m.le_succ (gv v x) := ((hmat (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ x
    rw [e]
    exact GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v _ (((hX x).1 hx).2.2 v).1
  have levF : ∀ φ : G k (m + 1) → ℂ, Lev S M φ → Lev S ((N ^ 2) ^ 5 ^ m) (act μc (act μ₀ φ)) := fun φ hφ =>
    (cut.2.2.2.2 _ (lev_le mx.md.2 (lev_le hle (lev0 φ hφ)))).1
  refine ⟨cv (cv μX μc) μ₀, u₀, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y hy
    obtain ⟨y₃, h₃, y₄, h₄, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y₁ h₁
    exact on_mul (on_mul (sX y₃ h₃).1 (cut.2.1 y₄ h₄).1) (on_mono hu (s0 y₂ h₂).1)
  · intro Λ hT hL
    rw [e1]
    have hT0 : IsPartialWhittakerType 1 S 0 (act μ₀ Λ) := whittakerType_act hT μ₀
    have hL0 : Lev S N (act μ₀ Λ) := lev_le hle (lev0 Λ hL)
    obtain ⟨d1, d2, d3⟩ := hD k m S N X _ (N ^ 2) μc _ U μX hq.1 mx cut mean _ hT0 hL0
    refine ⟨d1, fun h => d2 (ne0 Λ hT hL h), hW k m S N X _ (N ^ 2) μc _ U μX hq.1 mx cut mean _ hT0 hL0, fun h hh => ⟨fun hne => ?_, fun hne => ?_⟩⟩
    · obtain ⟨y, x, hx, hU, hOy, rfl⟩ := d3 h hh hne
      refine ⟨y, x, hU, hOy, (hX x).1 hx, rfl, ?_⟩
      have e : act μX (act μc (act μ₀ Λ)) (uh (EisensteinSums.cS S (y * x))) = psi (algebraMap k _ 1 * sup 0 y) * act μX (act μc (act μ₀ Λ)) (uh (EisensteinSums.cS S x)) :=
        d1.eqv y x hU hOy
      rw [cS_on hc hh, cS_on hc (mx.on x hx), map_one, one_mul] at e
      have e2 := mean.2.2 _ (levF Λ hL) x hx 1
      rw [one_mul] at e2
      rw [e, e2, mul_assoc]
    · have := hsup k m S _ _ h q3 (whittakerType_act (whittakerType_act hT0 μc) μX)
        (lev_act (hb.cmp k (m + 1)) q3.2.1.2.1 (fun z hz => (sX z hz).2.2) (levF Λ hL)) hh hne
      rw [logNorm_pow₃ (hb.ln k), logNorm_pow₃ (hb.ln k)] at this
      refine this.trans (le_of_eq ?_)
      push_cast
      ring
  · intro Θ hΘ hI hL
    constructor
    · rw [act_convolution]
      refine z0 Θ hΘ hI hL _ fun y hy => ?_
      obtain ⟨y₃, h₃, y₄, h₄, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y hy
      exact qs_localComponent u₀ m (((hmat (Ad k) (m + 1)).qs m).2.1 _ _ (sX y₃ h₃).2.1 (fun a b _ hab => (cut.2.1 y₄ h₄).2 a b hab))
    · rw [e1, ← act_convolution μc μ₀]
      refine hZ k m S u₀ N X _ (N ^ 2) μX _ hu mx mean Θ hΘ hI (lev_le leN hL) _ ?_
      rw [act_convolution]
      exact levF Θ (lev_univ hL)

end GeneralLinearForms.Proofs₂.LevelCutLocalIntegral
