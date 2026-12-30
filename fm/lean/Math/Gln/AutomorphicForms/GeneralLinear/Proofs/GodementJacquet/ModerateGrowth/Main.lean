import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ModerateGrowth.HeightBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.SiegelSetReduction → St_ht → St_ht2 → ModerateGrowthHeightBound := by
  intro hb hsie hht hht2 k _ _ _ n Φ M hc hQ hL hg
  have A := hb.cmp k n
  have Ln := hb.ln k
  have H := hht k n
  obtain ⟨c, -, hc2⟩ := hht2 k n
  obtain ⟨K, c0, hK, hS⟩ := hsie k n
  obtain ⟨B, hB⟩ : ∃ B, ∀ κ ∈ K, hh κ ≤ B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image H.cont.continuousOn
    exact ⟨B, fun κ hκ => hB (Set.mem_image_of_mem _ hκ)⟩
  choose Cx rx hx using hg
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun κ₀ => {κ | Near Set.univ 1 M (κ₀⁻¹ * κ)}) (fun κ₀ _ => by
    have hcont : Continuous fun κ : G k n => κ₀⁻¹ * κ := continuous_const.mul continuous_id
    have h1 : {y : G k n | Near Set.univ 1 M y} ∈ 𝓝 (κ₀⁻¹ * κ₀) := by rw [inv_mul_cancel]; exact A.opn 1 M one_pos
    exact (hcont.continuousAt (x := κ₀)).preimage_mem_nhds h1)
  refine ⟨c * t.sup rx, hc, (∑ z ∈ t, |Cx z|) * (3 * B ^ c * B * B) ^ t.sup rx, fun g => ?_⟩
  obtain ⟨γ, x, -, hκ⟩ := hS g
  obtain ⟨a, ha⟩ : ∃ a : G k n, a = dg fun i => zr k (x i) := ⟨_, rfl⟩
  rw [← ha] at hκ
  obtain ⟨κ, hκd⟩ : ∃ κ : G k n, κ = a⁻¹ * (rat γ * g) := ⟨_, rfl⟩
  rw [← hκd] at hκ
  obtain ⟨κ₀, hκ₀, hN⟩ : ∃ κ₀ ∈ t, Near Set.univ 1 M (κ₀⁻¹ * κ) := by
    simpa using hcov hκ
  obtain ⟨u, hu, hsp⟩ := split A M a κ κ₀ (fun v => by rw [ha]; exact gv_dg_zr_eq_one Ln x v) hN
  have e0 : rat γ * g = a * κ := by rw [hκd]; group
  have e1 : Φ g = Φ (jE (glInfiniteComponent (a * κ * κ₀⁻¹)) * κ₀) := by
    have q1 : Φ (rat γ * g) = Φ g := hQ γ g (fun p _ h => absurd p.2 (not_lt.2 h))
    exact q1.symm.trans ((congrArg Φ (e0.trans hsp)).trans (hL u _ hu))
  rw [e1]
  have TB := tb H c hc2 B g a κ κ₀ γ x ha hκd (hB κ hκ) (hB κ₀ (htK κ₀ hκ₀))
  have T1 : 1 ≤ hh (a * κ * κ₀⁻¹) := (H.one _).1
  have l1 := one_add_nm_ginf_le_hh (a * κ * κ₀⁻¹)
  have ny0 : 0 ≤ nm (glInfiniteComponent (a * κ * κ₀⁻¹)) := by unfold nm; positivity
  exact num _ (Cx κ₀) _ _ _ _ (rx κ₀) _ c _ (hx κ₀ _) ny0 (by linarith) T1 (fin_bd t Cx rx κ₀ hκ₀ _ T1)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) TB

end GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
