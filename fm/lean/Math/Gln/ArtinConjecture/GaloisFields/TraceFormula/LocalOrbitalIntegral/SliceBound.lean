import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.InverseEntryBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem slice_bound {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) (t : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a₁ a₂ : Q.x.G r, ‖a₁.val.det‖ * ‖a₂.val.det‖ = (Q.x.q : ℝ) ^ t →
      Q.SplitSliceIntegral n r Φ a₁ a₂ ≠ 0 → ∀ i j, ‖a₁.val i j‖ ≤ M ∧ ‖(a₁⁻¹).val i j‖ ≤ M ∧ ‖a₂.val i j‖ ≤ M ∧
        ‖(a₂⁻¹).val i j‖ ≤ M := by
  obtain ⟨-, ⟨C, hC, hCu, hsupp⟩, -⟩ := hT
  obtain ⟨R, hR0, hR⟩ := bound_C C hC hCu
  obtain ⟨δ, Dd, hδ, hdet⟩ := det_bounds_C C hC hCu
  obtain ⟨C₁, hC₁d⟩ : ∃ c : ℝ, c = (r.factorial : ℝ) * R ^ r + 1 := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := by rw [hC₁d]; positivity
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = (Q.x.q : ℝ) ^ t := ⟨_, rfl⟩
  have hTp : 0 < T := by rw [hTd]; exact zpow_pos (by linarith [one_lt_q Q.x]) t
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = min 1 (δ * T / C₁ ^ 2) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = max 1 (Dd * C₁ ^ 2 / T) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLd]; exact lt_min one_pos (by positivity)
  have hU : 1 ≤ U := by rw [hUd]; exact le_max_left _ _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = max 1 (max (R * U) (R / L)) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hEd]; exact le_max_left _ _
  obtain ⟨lo, hlod⟩ : ∃ lo : ℝ, lo = min (T * L ^ r / C₁) (T / (C₁ * U ^ r)) := ⟨_, rfl⟩
  have hlo : 0 < lo := by
    rw [hlod]; exact lt_min (by positivity) (div_pos hTp (mul_pos hC₁ (pow_pos (by linarith) r)))
  refine ⟨max E ((r.factorial : ℝ) * E ^ r / lo), (zero_le_one.trans hE1).trans (le_max_left _ _),
    fun a₁ a₂ hsl hne i j => ?_⟩
  obtain ⟨bM, bF, bF', hΦ⟩ := auxiliary_value_ne_zero Q _ _ Φ a₁ a₂ hne
  obtain ⟨hgu, z, hz⟩ := hsupp _ hΦ
  have hb := g_blocks Q n r hr a₁.val a₂.val bM bF bF' hgu
  have hgd := norm_det_g Q n r hr a₁ a₂ bM bF bF'
  obtain ⟨g, hgdef⟩ : ∃ g, g = (upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r *
      (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF') := ⟨_, rfl⟩
  rw [← hgdef] at hgu hz hb hgd
  set Z := ‖(z : Q.x.K)‖ with hZd
  set W := ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ with hWd
  set A := ‖a₁.val.det‖ with hAd
  set B := ‖a₂.val.det‖ with hBd
  have hZ : 0 < Z := norm_pos_iff.2 z.ne_zero
  have hWZ : W * Z = 1 := by rw [hWd, hZd, ← norm_mul, Units.inv_mul, norm_one]
  have hA : 0 < A := norm_pos_iff.2 (Matrix.isUnits_det_units a₁).ne_zero
  have hB : 0 < B := norm_pos_iff.2 (Matrix.isUnits_det_units a₂).ne_zero
  have e2 : ∀ i j, Z * ‖a₂.val i j‖ ≤ R := by
    intro i j
    have := (hR _ hz ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩).1
    rw [Matrix.smul_apply, (hb i j).1, smul_eq_mul, norm_mul] at this; exact this
  have e1 : ∀ i j, W * ‖a₁.val i j‖ ≤ R := by
    intro i j
    have := (hR _ hz ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩).2
    rw [inv_smul_entry _ z hgu, (hb i j).2, norm_mul] at this; exact this
  have h1 : Z ^ r * B ≤ C₁ := by
    have := det_norm_le (((z : Q.x.K)) • a₂.val) R fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact e2 i j
    rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin] at this
    rw [hC₁d]; linarith
  have h2 : W ^ r * A ≤ C₁ := by
    have := det_norm_le ((((z⁻¹ : Q.x.Kˣ) : Q.x.K)) • a₁.val) R fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact e1 i j
    rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin] at this
    rw [hC₁d]; linarith
  have hzg : ‖(((z : Q.x.K)) • g).det‖ = Z ^ n * B / A := by
    rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin, hgd]; ring
  have h3 : δ ≤ Z ^ n * B / A := hzg ▸ (hdet _ hz).1
  have h4 : Z ^ n * B / A ≤ Dd := hzg ▸ (hdet _ hz).2
  have hAB : A * B = T := by rw [hTd]; exact hsl
  obtain ⟨hZlo, hZhi⟩ := Z_bounds Z W A B T δ Dd C₁ (n - 2 * r) r n (by omega) (by omega) hZ hWZ hA hB hAB hδ hC₁
    h1 h2 h3 h4
  rw [← hLd] at hZlo
  rw [← hUd] at hZhi
  have ha₂ : ∀ i j, ‖a₂.val i j‖ ≤ E := by
    intro i j
    have : ‖a₂.val i j‖ ≤ R / L := by
      rw [le_div_iff₀ hL]
      calc ‖a₂.val i j‖ * L ≤ ‖a₂.val i j‖ * Z := mul_le_mul_of_nonneg_left hZlo (norm_nonneg _)
        _ = Z * ‖a₂.val i j‖ := mul_comm _ _
        _ ≤ R := e2 i j
    rw [hEd]; exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha₁ : ∀ i j, ‖a₁.val i j‖ ≤ E := by
    intro i j
    have : ‖a₁.val i j‖ ≤ R * U := by
      calc ‖a₁.val i j‖ = Z * (W * ‖a₁.val i j‖) := by rw [← mul_assoc, mul_comm Z W, hWZ, one_mul]
        _ ≤ U * R := mul_le_mul hZhi (e1 i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)
        _ = R * U := mul_comm _ _
    rw [hEd]; exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hAlo : lo ≤ A := by
    have hA1 : T * Z ^ r ≤ A * C₁ := by
      calc T * Z ^ r = A * (Z ^ r * B) := by rw [← hAB]; ring
        _ ≤ A * C₁ := mul_le_mul_of_nonneg_left h1 hA.le
    have hA2 : T * L ^ r / C₁ ≤ A := by
      rw [div_le_iff₀ hC₁]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hZlo r) hTp.le).trans hA1
    rw [hlod]; exact (min_le_left _ _).trans hA2
  have hBlo : lo ≤ B := by
    have hB1 : T * W ^ r ≤ B * C₁ := by
      calc T * W ^ r = B * (W ^ r * A) := by rw [← hAB]; ring
        _ ≤ B * C₁ := mul_le_mul_of_nonneg_left h2 hB.le
    have hW1 : 1 / U ≤ W := by
      rw [div_le_iff₀ (by linarith)]
      calc 1 = W * Z := hWZ.symm
        _ ≤ W * U := mul_le_mul_of_nonneg_left hZhi (norm_nonneg _)
    have hB2 : T / (C₁ * U ^ r) ≤ B := by
      rw [div_le_iff₀ (mul_pos hC₁ (pow_pos (by linarith) r))]
      have : T ≤ T * (W ^ r * U ^ r) := by
        have hwu : 1 ≤ W * U := by
          have := mul_le_mul_of_nonneg_right hW1 (by linarith : (0 : ℝ) ≤ U)
          rwa [div_mul_cancel₀ 1 (by linarith : U ≠ 0)] at this
        have : 1 ≤ W ^ r * U ^ r := by rw [← mul_pow]; exact one_le_pow₀ hwu
        nlinarith
      calc T ≤ T * (W ^ r * U ^ r) := this
        _ = (T * W ^ r) * U ^ r := by ring
        _ ≤ (B * C₁) * U ^ r := mul_le_mul_of_nonneg_right hB1 (pow_pos (by linarith) r).le
        _ = B * (C₁ * U ^ r) := by ring
    rw [hlod]; exact (min_le_right _ _).trans hB2
  refine ⟨(ha₁ i j).trans (le_max_left _ _), ?_, (ha₂ i j).trans (le_max_left _ _), ?_⟩
  · exact (inv_entry_bound a₁ E lo hE1 hlo ha₁ hAlo i j).trans (le_max_right _ _)
  · exact (inv_entry_bound a₂ E lo hE1 hlo ha₂ hBlo i j).trans (le_max_right _ _)
end ArtinGaloisProofs.SplitLocalKernelBlocks
