import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.HeightInequalities

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.IwasawaDecompositionExists → JacquetFunctionals.St_k2 → ArchimedeanRankinSelberg.BlockMatrixCyclicConjugation → ArchimedeanRankinSelberg.IwasawaBlockEntryBound → ArchimedeanRankinSelberg.WhittakerBlockPolynomialBound := by
  intro hiw k2 _ hhxy 𝕜 _ n r hr r₀ B₀ M₀
  obtain ⟨K, hK⟩ := hhxy 𝕜 n r hr
  refine ⟨2 * K * r₀, fun N => ⟨((K : ℝ) + 1) ^ ((2 * r + 1) * N) * |B₀ (K * (2 * r + 1) * N)| * (K : ℝ) ^ r₀ * 2 ^ (r * (K * r₀)) * (((n : ℝ) + 1) ^ 2) ^ M₀ (K * (2 * r + 1) * N),
    M₀ (K * (2 * r + 1) * N), fun W hW t Y o g B ho hB hg => ?_⟩⟩
  obtain ⟨y, τ, o', hy, ho', hX⟩ := hiw 𝕜 n (sg n ^ r * hY (dg t) Y * (sg n ^ r)⁻¹)
  have b1 := GeneralLinearForms.Proofs₂.MatrixEntryBounds₂.entryBound_mul _ _ 1 B zero_le_one (bnU hr.le o ((k2 𝕜 r).2.1 o o ho ho).1) hg
  have b2 := GeneralLinearForms.Proofs₂.MatrixEntryBounds₂.entryBound_mul _ _ 1 _ zero_le_one (bnS (𝕜 := 𝕜) (n := n) r) b1
  have eB : ((n : ℝ) + 1) * (((n : ℝ) + 1) * B * 1) * 1 = ((n : ℝ) + 1) ^ 2 * B := by ring
  rw [eB] at b2
  have hB2 : 1 ≤ ((n : ℝ) + 1) ^ 2 * B := by
    have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    nlinarith
  have G := hW.2.2 _ _ hB2 b2 (K * (2 * r + 1) * N) y τ o' hy ho'
  rw [← hX] at G
  beta_reduce at G
  rw [← fact hr.le] at G
  have f1 : ∀ i : Fin n, (1 : ℝ) ≤ if i.val + 1 < n then 1 + ‖(rt τ i).val‖ else 1 := fun i => by
    split_ifs
    · linarith [norm_nonneg (rt τ i).val]
    · exact le_rfl
  have eρ : ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt τ i).val‖) ^ (K * (2 * r + 1) * N) else 1) =
      (∏ i : Fin n, if i.val + 1 < n then 1 + ‖(rt τ i).val‖ else 1) ^ (K * (2 * r + 1) * N) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [eρ] at G
  have hρ := one_le_prod_of_forall_one_le _ f1
  have hroot : ∀ i j : Fin n, i.val + 1 = j.val → ‖(τ i).val‖ ≤ (∏ i : Fin n, if i.val + 1 < n then 1 + ‖(rt τ i).val‖ else 1) * ‖(τ j).val‖ := fun i j h => by
    rw [norm_eq_norm_ratio_mul_norm_succ τ i j h]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_of_forall_one_le _ f1 i)) (norm_nonneg _)
    rw [if_pos (h ▸ j.2)]; linarith
  obtain ⟨q1, q2, q3, q4⟩ := hK t Y y o' τ _ hy ho' hX hρ hroot
  generalize (∏ i : Fin n, if i.val + 1 < n then 1 + ‖(rt τ i).val‖ else 1) = ρ at *
  have hκ : 0 ≤ (K : ℝ) * ρ ^ K := by positivity
  have h1 := pa r (fun i => if i.val = 0 then ‖(t i).val‖⁻¹ else 0) (fun i => if i.val + 1 < r then ‖(rt t i).val‖ else 0) ‖fun a k => (t a).val⁻¹ * Y a k‖ ((K : ℝ) * ρ ^ K)
    (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> positivity) (norm_nonneg _)
    (fun i => by
      split_ifs with h
      · exact q1 i h
      · exact hκ)
    (fun i => by
      split_ifs with h
      · have h2 := q2 i ⟨i.val + 1, h⟩ rfl
        rw [norm_eq_norm_ratio_mul_norm_succ t i ⟨i.val + 1, h⟩ rfl] at h2
        exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr (Units.ne_zero _))
      · exact hκ)
    ((pi_norm_le_iff_of_nonneg hκ).2 fun a => (pi_norm_le_iff_of_nonneg hκ).2 fun k => by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (t a).ne_zero), mul_comm]
      exact q3 a k)
  have h1' : (1 + (K : ℝ) * ρ ^ K) ^ (2 * r + 1) ≤ (((K : ℝ) + 1) * ρ ^ K) ^ (2 * r + 1) :=
    pow_le_pow_left₀ (by positivity) (by have : 1 ≤ ρ ^ K := one_le_pow₀ hρ; nlinarith) _
  have h3 : 1 + ‖Y‖ ≤ 2 ^ r * hgt t * (1 + ‖fun a k => (t a).val⁻¹ * Y a k‖) := by
    refine (GeneralLinearForms.Proofs₂.LeftMajorant.one_add_norm_le_rescaled_mul_prod r _ t Y).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (p2h t) (by positivity)
  have G' : ‖W (sg n ^ r * hY (dg t * o) Y * g)‖ * ρ ^ (K * (2 * r + 1) * N) ≤
      |B₀ (K * (2 * r + 1) * N)| * (((n : ℝ) + 1) ^ 2 * B) ^ M₀ (K * (2 * r + 1) * N) * hgt τ ^ r₀ :=
    G.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (pow_nonneg (zero_le_one.trans (one_le_height₇ τ)) _))
  have F := fin _ ρ _ _ (hgt t) (hgt τ) ‖Y‖ _ _ K r r₀ N (norm_nonneg _) hρ
    (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity) (by linarith [norm_nonneg fun a k => (t a).val⁻¹ * Y a k]) (one_le_height₇ t) (zero_le_one.trans (one_le_height₇ τ)) (norm_nonneg _)
    (abs_nonneg _) (by positivity) G' (h1.trans h1') q4 h3
  refine F.trans (le_of_eq ?_)
  rw [mul_pow]; ring

end GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay
