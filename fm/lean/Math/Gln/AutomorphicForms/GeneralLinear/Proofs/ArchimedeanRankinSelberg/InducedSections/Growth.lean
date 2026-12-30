import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.Products

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.MatrixEntryBounds₂

theorem norm_modulusPow_unit {𝕜 : Type} [RCLike 𝕜] (t : 𝕜ˣ) (s : ℂ) : ‖mp t.val s‖ = md t.val ^ s.re := by
  rw [mp, Complex.norm_exp, Real.rpow_def_of_pos (modulus_unit_pos t)]
  congr 1
  rw [Complex.re_mul_ofReal]; ring

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.St_k2 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PrincipalSeriesModerateGrowth := by
  intro hk1 hk2 hch 𝕜 _ n L f hf
  obtain ⟨hcpt, -, hiw⟩ := hk2 𝕜 n
  obtain ⟨-, -, -, hc4, -⟩ := hch 𝕜
  have hcont : Continuous f := (hk1 𝕜 n f f hf.1 hf.1).1
  obtain ⟨B₀, hB₀⟩ := (hcpt.image hcont.norm).bddAbove
  have hB₀' : ∀ o : GL (Fin n) 𝕜, IsUnitaryGL o → ‖f o‖ ≤ B₀ := fun o ho => hB₀ ⟨o, ho, rfl⟩
  let σ : Fin n → ℝ := fun i => (L.getD i 0).2.re + (((n : ℂ) - 1) / 2 - i.val).re
  let N : ℕ := ∑ i, ⌈|σ i|⌉₊
  refine ⟨dd 𝕜 * N * n, fun g => ⟨hcont.comp (continuous_const.mul continuous_id), ?_⟩⟩
  obtain ⟨D, hD1, hD⟩ := exists_entryBound g
  set q : ℝ := ((n : ℝ) + 1) * (((n : ℝ) + 1) * D) with hq
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq1 : 1 ≤ q := by rw [hq]; nlinarith [mul_nonneg hn0 hn0, mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ D)]
  refine ⟨|B₀| * q ^ (dd 𝕜 * N * n), fun x C hC hx => ?_⟩
  simp only [MonoidHom.id_apply]
  have hb := entryBound_mul g x D C (by linarith) hD hx
  obtain ⟨y, t, o, hy, ho, hgx, ht⟩ := hiw (g * x) _ hb
  set E : ℝ := q * C with hE
  have hE1 : 1 ≤ E := by rw [hE]; nlinarith
  have htE : ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ E := by
    intro j
    refine le_trans (ht j) ?_
    rw [hE, hq]
    have : 0 ≤ ((n : ℝ) + 1) * C * D := by positivity
    nlinarith
  rw [hgx, hf.2 y t o hy, norm_mul, Finset.prod_mul_distrib, norm_mul, norm_prod, norm_prod]
  have hterm : ∀ i : Fin n, ‖ch (L.getD i 0) (t i)‖ * ‖mp (t i).val (((n : ℂ) - 1) / 2 - i.val)‖ ≤ (E ^ dd 𝕜) ^ N := by
    intro i
    rw [((hc4 _).2.2 (t i) (t i)).2.2.2.2.1, norm_modulusPow_unit, ← Real.rpow_add (modulus_unit_pos _)]
    have b1 : md (t i).val ≤ E ^ dd 𝕜 := by
      unfold md; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_max_left _ _) (htE i)) _
    have b2 : (md (t i).val)⁻¹ ≤ E ^ dd 𝕜 := by
      unfold md; rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (le_trans (le_max_right _ _) (htE i)) _
    refine le_trans (rpow_le_pow_natCeil_abs _ _ (σ i) (modulus_unit_pos _) (one_le_pow₀ hE1) b1 b2) ?_
    exact pow_le_pow_right₀ (one_le_pow₀ hE1) (Finset.single_le_sum (f := fun i => ⌈|σ i|⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hprod : (∏ i : Fin n, ‖ch (L.getD i 0) (t i)‖) * (∏ i : Fin n, ‖mp (t i).val (((n : ℂ) - 1) / 2 - i.val)‖) ≤ ((E ^ dd 𝕜) ^ N) ^ n := by
    rw [← Finset.prod_mul_distrib]
    calc _ ≤ ∏ _i : Fin n, (E ^ dd 𝕜) ^ N := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hterm i
      _ = _ := by simp
  have hfo : ‖f o‖ ≤ |B₀| := le_trans (hB₀' o ho) (le_abs_self _)
  calc _ ≤ ((E ^ dd 𝕜) ^ N) ^ n * |B₀| := by gcongr
    _ = |B₀| * q ^ (dd 𝕜 * N * n) * C ^ (dd 𝕜 * N * n) := by rw [← pow_mul, ← pow_mul, hE, mul_pow]; ring

end GeneralLinearForms.Proofs₂.PrincipalSeriesGrowth
