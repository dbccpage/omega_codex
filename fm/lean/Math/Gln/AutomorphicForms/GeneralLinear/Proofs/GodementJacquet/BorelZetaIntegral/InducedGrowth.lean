import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.EntryBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
  {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem grow (hL : Lc μ Kp Ts) {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (f : GL (Fin n) K → ℂ) (hI : Ind χ f) (hf : Continuous f) :
    ∃ (r : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖f g‖ ≤ B * C ^ r := by
  obtain ⟨c, hc⟩ := hχ.1
  obtain ⟨B0, hB0⟩ := (hL.cpt n).1.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := (n : ℝ) + 1 with hM
  refine ⟨n * (c + n), max B0 0 * M ^ (n * (c + n)), by positivity, fun g C hC hg => ?_⟩
  obtain ⟨y, t, κ, hy, hκ, rfl, ht⟩ := hL.iw n g C hg
  rw [hI y t κ hy, norm_mul, norm_prod]
  have hMC : 0 ≤ M * C := by positivity
  have hfac : ∀ i : Fin n, ‖χ i (t i) * ((‖(t i : K)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)‖ ≤ (M * C) ^ (c + n) := by
    intro i
    have hm : max ‖(t i).val‖ ‖(t i).val‖⁻¹ ≤ M * C := (ht i).trans (by rw [hM]; nlinarith)
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), pow_add]
    have h1 : ‖χ i (t i)‖ ≤ (M * C) ^ c := (hc i (t i)).trans (pow_le_pow_left₀ (by positivity) hm c)
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have he : |((n : ℝ) - 1) / 2 - i.val| ≤ (n : ℕ) := by
      rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
    have h2 := rpow_le (t i) _ n _ he hm
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hp : ∏ i : Fin n, ‖χ i (t i) * ((‖(t i : K)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)‖ ≤ (M * C) ^ (n * (c + n)) := by
    calc _ ≤ ∏ _i : Fin n, (M * C) ^ (c + n) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hfac i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (c + n) n]
  have hfk : ‖f κ‖ ≤ max B0 0 := (hB0 κ hκ).trans (le_max_left _ _)
  calc _ ≤ (M * C) ^ (n * (c + n)) * max B0 0 := mul_le_mul hp hfk (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem lg (hL : Lc μ Kp Ts) {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (f : GL (Fin n) K → ℂ) (hI : Ind χ f) (hf : Continuous f) :
    LG (MonoidHom.id _) f := by
  obtain ⟨r, B, hB, h⟩ := grow hL hχ f hI hf
  refine ⟨r, fun g => ⟨hf.comp (continuous_const.mul continuous_id), B * GodementJacquet.sz g ^ r, fun x C hC hx => ?_⟩⟩
  have h1 := one_le_sz g
  have := h (g * x) (GodementJacquet.sz g * C) (by nlinarith) (bn_sz_mul_mul_left g x C (by linarith) hx)
  simp only [MonoidHom.id_apply]
  calc _ ≤ _ := this
    _ = _ := by rw [mul_pow]; ring
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
