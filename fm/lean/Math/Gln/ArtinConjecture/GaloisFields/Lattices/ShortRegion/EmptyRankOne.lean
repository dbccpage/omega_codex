import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.ArithmeticGeometricMean
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.CuspCutOff
open ArtinGalois.Z ArtinGalois.BorelNearCutoff ArtinSoluble

theorem shortEmpty1 : ShortEmpty1 := by
  intro K _ _ X z hz hs
  obtain ⟨v, hv, hl, hn⟩ := hs
  set t := v 0 with ht_def
  have hvt : v = fun _ => t := by funext i; rw [Subsingleton.elim i 0]
  have ht : t ≠ 0 := by intro h0; apply hv; rw [hvt, h0]; rfl
  rw [hvt] at hl hn
  have hA := inv_abs_norm_le_adet z.2.out t ht hl
  have hy : ∀ σ : X.Φ, 0 < z.1 σ 0 0 := by
    intro σ
    have h0 := (hz σ).diag_pos (i := 0)
    rw [hermitianMatrix_fin_one] at h0
    simpa using h0
  have hvlen : X.columnLength z.1 (fun _ => t) = ∑ σ : X.Φ, ‖σ.1 t‖ ^ 2 / z.1 σ 0 0 := by
    unfold Setup.columnLength
    apply Finset.sum_congr rfl
    intro σ _
    rw [hermitianMatrix_fin_one]
    exact re_dotProduct_inv_mulVec_eq_norm_sq_div _ (hy σ) _
  have hdete : X.detProduct₂ z.1 = ∏ σ : X.Φ, z.1 σ 0 0 := by
    unfold Setup.detProduct₂
    apply Finset.prod_congr rfl
    intro σ _
    rw [hermitianMatrix_fin_one, Matrix.det_fin_one]
    simp
  have : Nonempty X.Φ := by
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    by_cases h : σ ∈ X.Φ
    · exact ⟨⟨σ, h⟩⟩
    · exact ⟨⟨_, not_not.1 (fun h' => h ((X.typ σ).2 h'))⟩⟩
  have hN : (∏ σ : X.Φ, ‖σ.1 t‖ ^ 2) = |(Algebra.norm ℚ t : ℝ)| := by
    rw [Finset.prod_pow, Finset.prod_coe_sort X.Φ (fun σ => ‖σ t‖), prod_Phi_sq X.Φ X.typ t, abs_norm_eq_prod]
  have hpos : 0 < |(Algebra.norm ℚ t : ℝ)| := by
    rw [abs_pos]; exact_mod_cast (Algebra.norm_ne_zero_iff).2 ht
  have hP : 1 ≤ (∏ σ : X.Φ, ‖σ.1 t‖ ^ 2) * Setup.adet z.2.out := by
    rw [hN]
    calc (1 : ℝ) = |(Algebra.norm ℚ t : ℝ)| * |(Algebra.norm ℚ t : ℝ)|⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ |(Algebra.norm ℚ t : ℝ)| * Setup.adet z.2.out := by gcongr
  have hA0 : 0 ≤ Setup.adet z.2.out := le_trans (by positivity) hA
  have key := arithmeticGeometricMean_key_card_le (fun σ : X.Φ => ‖σ.1 t‖ ^ 2) (fun σ => z.1 σ 0 0) (fun _ => by positivity) hy _ hA0 hP
  have hc : (1 : ℝ) ≤ Fintype.card X.Φ := by exact_mod_cast Fintype.card_pos
  unfold Setup.scaleFreeLength Setup.m at hn
  rw [hvlen, hdete] at hn
  simp only [Nat.cast_one, one_mul] at hn
  linarith

end ArtinGaloisProofs.CuspCutOff
