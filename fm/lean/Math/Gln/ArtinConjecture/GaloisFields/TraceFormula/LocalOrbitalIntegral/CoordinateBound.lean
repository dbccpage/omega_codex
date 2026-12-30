import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.BlockFormulas
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem psi_ball (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : x.K, ‖y‖ ≤ ρ → (D.ψ y : ℂ) = 1 := by
  haveI := SymplecticTransfer.fvProper x.v
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : D.dx.IsAddHaarMeasure := D.haar
  have hself := D.self
  set L := {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} with hL
  have hL0 : D.dx L ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hself; exact zero_ne_one hself
  have : ∃ b ∈ L, b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hL0
    exact measure_mono_null (fun b hb => (hc b hb : b = 0)) (measure_singleton 0)
  obtain ⟨b, hb, hb0⟩ := this
  refine ⟨‖b‖, norm_pos_iff.2 hb0, fun y hy => ?_⟩
  have h1 : ‖y * b⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv]
    calc ‖y‖ * ‖b‖⁻¹ ≤ ‖b‖ * ‖b‖⁻¹ := mul_le_mul_of_nonneg_right hy (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 hb0)
  have h2 := hb (y * b⁻¹) h1
  rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one] at h2
  rw [h2]; simp
theorem norm_entry_le_sum_norm_entries {K : Type} [NormedField K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (c d : Fin r) :
    ‖A c d‖ ≤ ∑ c' : Fin r, ∑ d' : Fin r, ‖A c' d'‖ := by
  have h1 : ‖A c d‖ ≤ ∑ d' : Fin r, ‖A c d'‖ :=
    Finset.single_le_sum (f := fun d' => ‖A c d'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ d)
  have h2 : ∑ d' : Fin r, ‖A c d'‖ ≤ ∑ c' : Fin r, ∑ d' : Fin r, ‖A c' d'‖ :=
    Finset.single_le_sum (f := fun c' => ∑ d' : Fin r, ‖A c' d'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ c)
  exact h1.trans h2

theorem exists_ne_entry {K : Type} [Field K] {r : ℕ} (hr1 : 1 ≤ r) (a : GL (Fin r) K) : ∃ i j, a.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : a.val = 0 := Matrix.ext fun i j => h i j
  have hu : IsUnit a.val.det := Matrix.isUnits_det_units a
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [h0, Matrix.det_zero] at hu
  exact not_isUnit_zero hu

theorem beta_bound {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) (a₁ a₂ : Q.x.G r) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (bM : QL.InertMiddleCoordinates n r → Q.x.K) (B B' : QL.OffBlockIndex n r → Q.x.K),
      Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM B)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 B')) ≠ 0 →
      ∀ c : Fin r, ‖B (ix n r hr c)‖ ≤ β ∧ ‖B' (ix n r hr c)‖ ≤ β := by
  obtain ⟨-, ⟨C, hC, hCu, hsupp⟩, -⟩ := hT
  obtain ⟨R, hR0, hR⟩ := bound_C C hC hCu
  obtain ⟨i₁, j₁, h₁⟩ := exists_ne_entry hr1 a₁
  obtain ⟨i₂, j₂, h₂⟩ := exists_ne_entry hr1 a₂
  have n₁ : 0 < ‖a₁.val i₁ j₁‖ := norm_pos_iff.2 h₁
  have n₂ : 0 < ‖a₂.val i₂ j₂‖ := norm_pos_iff.2 h₂
  obtain ⟨M₁, hM₁d⟩ : ∃ M, M = ∑ c' : Fin r, ∑ d' : Fin r, ‖(a₁⁻¹).val c' d'‖ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂d⟩ : ∃ M, M = ∑ c' : Fin r, ∑ d' : Fin r, ‖(a₂⁻¹).val c' d'‖ := ⟨_, rfl⟩
  have hM₁ : 0 ≤ M₁ := hM₁d ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM₂ : 0 ≤ M₂ := hM₂d ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨Z₁, hZ₁d⟩ : ∃ Z, Z = R / ‖a₂.val i₂ j₂‖ := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂d⟩ : ∃ Z, Z = R / ‖a₁.val i₁ j₁‖ := ⟨_, rfl⟩
  have hZ₁ : 0 ≤ Z₁ := hZ₁d ▸ div_nonneg hR0 (norm_nonneg _)
  have hZ₂ : 0 ≤ Z₂ := hZ₂d ▸ div_nonneg hR0 (norm_nonneg _)
  have hβ₁ : 0 ≤ M₁ * (Z₁ * R) := mul_nonneg hM₁ (mul_nonneg hZ₁ hR0)
  have hβ₂ : 0 ≤ M₂ * (Z₂ * R) := mul_nonneg hM₂ (mul_nonneg hZ₂ hR0)
  refine ⟨M₁ * (Z₁ * R) + M₂ * (Z₂ * R), add_nonneg hβ₁ hβ₂, fun bM B B' hΦ c => ?_⟩
  obtain ⟨hgu, z, hz⟩ := hsupp _ hΦ
  have hb := g_blocks Q n r hr a₁.val a₂.val bM B B' hgu
  have hY1 := topRows_eq_inv_mul_bottomRows_inv Q n r hr a₁ a₂ bM B B' hgu c ⟨r, by omega⟩
  have hY2 := Y2_formula Q n r hr a₁ a₂ bM B B' hgu c ⟨r, by omega⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = (upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM B)⁻¹ * blockSwapMatrix (K := Q.x.K) n r *
      (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 B') := ⟨_, rfl⟩
  rw [← hgdef] at hgu hz hb hY1 hY2
  have hz1 : ‖(z : Q.x.K)‖ ≤ Z₁ := by
    rw [hZ₁d]
    have := (hR _ hz ⟨n - r + i₂.val, by omega⟩ ⟨j₂.val, by omega⟩).1
    rw [Matrix.smul_apply, (hb i₂ j₂).1, smul_eq_mul, norm_mul] at this
    rw [le_div_iff₀ n₂]; exact this
  have hz2 : ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ Z₂ := by
    rw [hZ₂d]
    have := (hR _ hz ⟨n - r + i₁.val, by omega⟩ ⟨j₁.val, by omega⟩).2
    rw [inv_smul_entry _ z hgu, (hb i₁ j₁).2, norm_mul] at this
    rw [le_div_iff₀ n₁]; exact this
  have hginv : ∀ e f, ‖g⁻¹ e f‖ ≤ Z₁ * R := by
    intro e f
    have h := (hR _ hz e f).2
    rw [inv_smul_entry _ z hgu, norm_mul] at h
    have e1 : ‖g⁻¹ e f‖ = ‖(z : Q.x.K)‖ * (‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * ‖g⁻¹ e f‖) := by
      rw [← mul_assoc, ← norm_mul, Units.mul_inv, norm_one, one_mul]
    rw [e1]; exact mul_le_mul hz1 h (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hZ₁
  have hgg : ∀ e f, ‖g e f‖ ≤ Z₂ * R := by
    intro e f
    have h := (hR _ hz e f).1
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul] at h
    have e1 : ‖g e f‖ = ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * (‖(z : Q.x.K)‖ * ‖g e f‖) := by
      rw [← mul_assoc, ← norm_mul, Units.inv_mul, norm_one, one_mul]
    rw [e1]; exact mul_le_mul hz2 h (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hZ₂
  constructor
  · have hY : Q.splitLocalYElement n r bM B ⟨c.val, by omega⟩ ⟨r, by omega⟩ = B (ix n r hr c) :=
      Y_row_first Q n r hr bM B ⟨c.val, by omega⟩ ⟨r, by omega⟩ (by simp) (by simp)
    rw [← hY, hY1]
    refine (ultrametric_norm_sum_le₅ _ _ _ hβ₁ fun d _ => ?_).trans (le_add_of_nonneg_right hβ₂)
    rw [norm_mul]
    exact mul_le_mul (hM₁d ▸ norm_entry_le_sum_norm_entries _ c d) (hginv _ _) (norm_nonneg _) hM₁
  · have hY : Q.splitLocalYElement n r 0 B' ⟨c.val, by omega⟩ ⟨r, by omega⟩ = B' (ix n r hr c) :=
      Y_row_first Q n r hr 0 B' ⟨c.val, by omega⟩ ⟨r, by omega⟩ (by simp) (by simp)
    rw [← hY, hY2]
    refine (ultrametric_norm_sum_le₅ _ _ _ hβ₂ fun d _ => ?_).trans (le_add_of_nonneg_left hβ₁)
    rw [norm_mul]
    exact mul_le_mul (hM₂d ▸ norm_entry_le_sum_norm_entries _ c d) (hgg _ _) (norm_nonneg _) hM₂
end ArtinGaloisProofs.SplitLocalKernelBlocks
