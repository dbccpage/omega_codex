import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalGammaFactor.GL1Integral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF}

def E1 (m : ℕ) (h : x.G 1) : x.G (m + 1) := RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det h)

theorem det_E1 (m : ℕ) (h : x.G 1) : (E1 m h).val.det = h.val.det := by
  simp only [E1, RamanujanSelberg.blockScalarDiagonal, det_diagonal, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ]
  simp

theorem blk_eq (m : ℕ) (h : x.G 1) (u : Fin 0 × Fin 1 → x.K) :
    LocalCorrespondence.blk (m + 2) h u = QL.d1 (E1 m h).val := by
  ext i j
  simp only [LocalCorrespondence.blk, QL.d1, E1, RamanujanSelberg.blockScalarDiagonal, Matrix.of_apply, Matrix.diagonal_apply]
  have h00 : ∀ (a b : Fin 1), h.val a b = (GeneralLinearGroup.det h : x.K) := by
    intro a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | rfl | (exfalso; omega) | rw [h00]

theorem diagonal_det_eq_self_gl_one (g : x.G 1) : RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.val_det_apply]

theorem sc_bounds {m : ℕ} (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 2)) (hSC : σ.SC) (W : x.G (m + 2) → ℂ)
    (hW : W ∈ σ.Wh D.ψ) : ∃ δ Δ : ℝ, 0 < δ ∧ ∀ (h : x.G 1) (u : Fin 0 × Fin 1 → x.K),
      LocalCorrespondence.ev W (LocalCorrespondence.blk (m + 2) h u) ≠ 0 → δ ≤ ‖h.val.det‖ ∧ ‖h.val.det‖ ≤ Δ := by
  obtain ⟨C, hC, hsupp⟩ := ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds x D.ψ D.cont D.ne (m + 1) σ hSC W hW
  have c1 : Continuous fun g : x.G (m + 1) => ‖g.val.det‖ :=
    continuous_norm.comp (Continuous.matrix_det Units.continuous_val)
  have c2 : Continuous fun g : x.G (m + 1) => ‖(g⁻¹).val.det‖ :=
    continuous_norm.comp (Continuous.matrix_det Units.continuous_coe_inv)
  obtain ⟨Δ, hΔ⟩ := hC.exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨Δ', hΔ'⟩ := hC.exists_bound_of_continuousOn c2.continuousOn
  refine ⟨(max Δ' 1)⁻¹, Δ, by positivity, fun h u hne => ?_⟩
  rw [blk_eq] at hne
  obtain ⟨v, c, ⟨hvT, hv1⟩, hc, hEq⟩ := hsupp (E1 m h) hne
  have hdv : v.val.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hvT]; simp [hv1]
  have hdet : ‖h.val.det‖ = ‖c.val.det‖ := by
    rw [← det_E1 m h, hEq, Units.val_mul, det_mul, hdv, one_mul]
  have hinv : ‖c.val.det‖ * ‖(c⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
  have b1 := hΔ c hc
  have b2 := hΔ' c hc
  simp only [norm_norm] at b1 b2
  refine ⟨?_, hdet ▸ b1⟩
  rw [hdet]
  have hpos : 0 < ‖c.val.det‖ := by
    rcases (norm_nonneg c.val.det).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hinv; exact absurd hinv zero_ne_one
  rw [inv_le_comm₀ (by positivity) hpos]
  calc ‖c.val.det‖⁻¹ = ‖(c⁻¹).val.det‖ := by
        rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hpos.ne', mul_comm, hinv]
    _ ≤ max Δ' 1 := le_trans b2 (le_max_left _ _)
end ArtinGaloisProofs.LaurentFunctionalEquation
