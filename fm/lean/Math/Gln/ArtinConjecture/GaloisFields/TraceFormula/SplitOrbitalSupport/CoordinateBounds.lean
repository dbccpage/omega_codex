import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.BlockEquations
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes

section coords
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n r : ℕ}
  (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K)
  (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)

theorem pA (hr : r ≤ n) (p : QL.TA n r) :
    bA p = (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ := by
  have h1 : p.1.1 < p.1.2 := p.2.1
  have h1' : p.1.1.val < p.1.2.val := h1
  have h2 : p.1.2.val < n - 2 * r := p.2.2
  rw [G_low Q bA bB Z a z hr (by simp)]
  have hne : (⟨r + p.1.1.val, by omega⟩ : Fin n) ≠ ⟨r + p.1.2.val, by omega⟩ := fun e => by
    simp [Fin.ext_iff] at e; omega
  simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]
  rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
  congr 1
  ext <;> simp

theorem pB (hr : r ≤ n) (p : QL.UpperTriangularTailIndex n r) :
    bB p = (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ := by
  have h1 : p.1.1 < p.1.2 := p.2.1
  have h1' : p.1.1.val < p.1.2.val := h1
  have h2 : n - 2 * r ≤ p.1.2.val := p.2.2
  rw [G_low Q bA bB Z a z hr (by simp)]
  have hne : (⟨r + p.1.1.val, by omega⟩ : Fin n) ≠ ⟨r + p.1.2.val, by omega⟩ := fun e => by
    simp [Fin.ext_iff] at e; omega
  simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]
  rw [dif_pos (by simp; omega), dif_neg (by simp; omega)]
  congr 1
  ext <;> simp

theorem pZ (hr : r ≤ n) (p : Fin r × Fin (n - r - 1)) :
    Z p = (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) ⟨p.1.val, by omega⟩ ⟨r + 1 + p.2.val, by omega⟩ := by
  rw [section_mul_block_mul_column_apply_of_gt Q bA bB Z a z hr (by first | omega | (simp; done) | (simp; omega))]
  have hne : (⟨p.1.val, by omega⟩ : Fin n) ≠ ⟨r + 1 + p.2.val, by omega⟩ := fun e => by
    simp [Fin.ext_iff] at e; omega
  simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1
  ext <;> simp <;> omega

theorem pz (hrn : r < n) (ha : IsUnit a.det) (i : Fin r) :
    z i = ∑ j, a⁻¹ i j * (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) ⟨j.val, by omega⟩ ⟨r, hrn⟩ := by
  have e : ∀ j : Fin r, (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) ⟨j.val, by omega⟩ ⟨r, hrn⟩ = (a *ᵥ z) j :=
    fun j => by rw [G_r Q bA bB Z a z hrn.le (by simp) rfl]; rfl
  simp only [e]
  have : a⁻¹ *ᵥ (a *ᵥ z) = z := by rw [mulVec_mulVec, nonsing_inv_mul _ ha, one_mulVec]
  exact (congrFun this i).symm

end coords

theorem expo {q δ Z c : ℝ} {a l : ℤ} {β n : ℕ} (hq : 1 < q) (hδ : 0 < δ) (hZ0 : 0 ≤ Z) (hc : 0 ≤ c)
    (hZ : Z ≤ c * q ^ l) (h : δ ≤ Z ^ n * q ^ (-a)) (hX : c ^ n / δ ≤ q ^ β) : a ≤ n * l + β := by
  by_contra hlt
  have hlt : (n : ℤ) * l + β < a := lt_of_not_ge hlt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1 : Z ^ n ≤ c ^ n * q ^ ((n : ℤ) * l) := by
    calc Z ^ n ≤ (c * q ^ l) ^ n := pow_le_pow_left₀ hZ0 hZ n
      _ = c ^ n * q ^ ((n : ℤ) * l) := by rw [mul_pow, ← zpow_natCast (q ^ l), ← _root_.zpow_mul, mul_comm l]
  have h2 : q ^ ((n : ℤ) * l) * q ^ (-a) ≤ q ^ (-(β : ℤ) - 1) := by
    rw [← zpow_add₀ hq0.ne']
    exact zpow_le_zpow_right₀ hq.le (by omega)
  have h3 : c ^ n ≤ δ * q ^ β := by
    rwa [div_le_iff₀ hδ, mul_comm] at hX
  have h4 : δ ≤ c ^ n * q ^ (-(β : ℤ) - 1) := by
    calc δ ≤ Z ^ n * q ^ (-a) := h
      _ ≤ c ^ n * q ^ ((n : ℤ) * l) * q ^ (-a) := mul_le_mul_of_nonneg_right h1 (zpow_nonneg hq0.le _)
      _ = c ^ n * (q ^ ((n : ℤ) * l) * q ^ (-a)) := by ring
      _ ≤ c ^ n * q ^ (-(β : ℤ) - 1) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hc _)
  have h5 : q ^ (-(β : ℤ) - 1) = (q ^ β)⁻¹ * q⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hq0.ne', _root_.zpow_neg, zpow_natCast, _root_.zpow_neg_one]
  rw [h5] at h4
  have hqβ : 0 < q ^ β := pow_pos hq0 _
  have h6 : c ^ n * ((q ^ β)⁻¹ * q⁻¹) ≤ δ * q⁻¹ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hq0.le)
    rw [← div_eq_mul_inv, div_le_iff₀ hqβ]; exact h3
  have h7 : δ * q⁻¹ < δ := by
    rw [mul_inv_lt_iff₀ hq0]; nlinarith
  linarith

theorem inv_up {u v w W R : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hwW : w * W = 1)
    (h : v * w ≤ u⁻¹ * R) : u ≤ R * v⁻¹ * W := by
  have hW : W = w⁻¹ := eq_inv_of_mul_eq_one_right hwW
  have key : u * (v * w) ≤ R := by
    calc u * (v * w) ≤ u * (u⁻¹ * R) := mul_le_mul_of_nonneg_left h hu.le
      _ = R := by field_simp
  rw [hW, show R * v⁻¹ * w⁻¹ = R / (v * w) by field_simp, le_div_iff₀ (by positivity)]
  exact key

variable {x : LocalCorrespondence.LF}

theorem det_lb {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) x.K)} (hS : IsCompact S) (hu : ∀ s ∈ S, IsUnit s.det) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, δ ≤ ‖s.det‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun s hs => hs.elim⟩
  obtain ⟨s₀, hs₀, hmin⟩ := hS.exists_isMinOn hne (continuous_norm.comp (continuous_id.matrix_det)).continuousOn
  exact ⟨‖s₀.det‖, norm_pos_iff.2 (hu s₀ hs₀).ne_zero, fun s hs => hmin hs⟩

end ArtinGaloisProofs.IwasawaCoordinateBounds
