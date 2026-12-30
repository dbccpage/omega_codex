import Gln.Functoriality.TensorProducts.PairFamilies.InvolutionJacquetIntegral
import Gln.ForMathlib.Compatibility.MemLp
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem low_inv {b : G 𝕜 n} (hb : b.valᵀ.BlockTriangular id) :
    (Jn n 𝕜 * tr b * Jn n 𝕜).valᵀ.BlockTriangular id ∧ ∀ a, (Jn n 𝕜 * tr b * Jn n 𝕜).val a a = (b.val a.rev a.rev)⁻¹ := by
  have hc : (tr b⁻¹).val.BlockTriangular id := fun i j hij => by
    rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_val, inv_inv]; exact hb hij
  obtain ⟨h1, h2⟩ := AutomorphicRepresentationsGL.Loc.tri_inv hc
  have e : (tr b⁻¹)⁻¹ = tr b := by rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_inv, inv_inv]
  rw [e] at h1 h2
  refine ⟨fun i j hij => ?_, fun a => ?_⟩
  · show (Jn n 𝕜 * tr b * Jn n 𝕜).val j i = 0
    rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_conj]
    exact h1 (Fin.rev_lt_rev.2 hij)
  · rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_conj, h2, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_val, inv_inv]
theorem LSec_til {χ χ' : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} (hq : ∀ a, IsQuasiCharacter₂ (χ a))
    (h' : ∀ a x, x ≠ 0 → χ' a x = (χ a.rev x)⁻¹) (hf : IsLowerBorelSection χ f) : IsLowerBorelSection χ' (contragredientWhittaker f) := by
  refine ⟨hf.1.comp (continuous_const.mul ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_cont), fun b g hb => ?_⟩
  obtain ⟨l1, l2⟩ := low_inv hb
  show f (Jn n 𝕜 * tr (b * g)) = _ * f (Jn n 𝕜 * tr g)
  rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_tr_mul, hf.2 _ _ l1]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun a _ => ?_
  have ne := G4.low_diag hb a
  simp only [Fin.revPerm_apply, l2, Fin.rev_rev]
  rw [h' a _ ne, G4.qc_inv (hq _) ne, G4.ab_inv ne, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.rho_rev, neg_neg]
theorem one_le_max {x : ℝ} (h : 0 < x) : 1 ≤ max x x⁻¹ :=
  (le_total 1 x).elim (fun h1 => le_max_of_le_left h1) fun h1 => le_max_of_le_right ((one_le_inv₀ h).2 h1)
theorem gauge_nonneg_local (β : ℝ) (N : ℕ) (g : G 𝕜 n) : 0 ≤ gg β N g := by
  unfold gg
  refine mul_nonneg (Finset.prod_nonneg fun a _ => ?_) (Finset.prod_nonneg fun p _ => ?_)
  · have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
    exact mul_nonneg (Real.rpow_nonneg this.le _) (Real.rpow_nonneg (this.le.trans (le_max_left _ _)) _)
  · have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g p.1.1
    have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g p.1.2
    positivity
theorem gauge_monotone_exponent {β β' : ℝ} (h : β ≤ β') (N : ℕ) (g : G 𝕜 n) : gg β N g ≤ gg β' N g := by
  unfold gg
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_)
    (Finset.prod_nonneg fun p _ => by have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g p.1.1; have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g p.1.2; positivity)
  · have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
    exact mul_nonneg (Real.rpow_nonneg this.le _) (Real.rpow_nonneg (this.le.trans (le_max_left _ _)) _)
  have p := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_max p) ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left h (by positivity)
variable {Y : Type} [TopologicalSpace Y] {b : Bool}
theorem Fam.smul {V : Y → Fn 𝕜 n} (h : Fam b V) (c : ℂ) : Fam b fun y => c • V y := by
  refine ⟨fun y u hu g => ?_, ?_, fun S hS => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h.ne y u hu g]; ring
  · exact continuous_const.mul h.cont
  · obtain ⟨β, hβ, hB⟩ := h.bd S hS
    refine ⟨β, hβ, fun N => ?_⟩
    obtain ⟨B, hB⟩ := hB N
    refine ⟨‖c‖ * B, fun y hy g => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB y hy g) (norm_nonneg _)
theorem Fam.add {V V' : Y → Fn 𝕜 n} (h : Fam b V) (h' : Fam b V') : Fam b fun y => V y + V' y := by
  refine ⟨fun y u hu g => ?_, h.cont.add h'.cont, fun S hS => ?_⟩
  · simp only [Pi.add_apply, h.ne y u hu g, h'.ne y u hu g]; ring
  · obtain ⟨β, hβ, hB⟩ := h.bd S hS
    obtain ⟨β', hβ', hB'⟩ := h'.bd S hS
    refine ⟨max β β', le_max_of_le_left hβ, fun N => ?_⟩
    obtain ⟨B, hB⟩ := hB N
    obtain ⟨B', hB'⟩ := hB' N
    refine ⟨|B| + |B'|, fun y hy g => ?_⟩
    have g1 := gauge_monotone_exponent (le_max_left β β') N g
    have g2 := gauge_monotone_exponent (le_max_right β β') N g
    have q := gauge_nonneg_local β N g
    have q' := gauge_nonneg_local β' N g
    calc ‖(V y + V' y) g‖ ≤ ‖V y g‖ + ‖V' y g‖ := norm_add_le _ _
      _ ≤ B * gg β N g + B' * gg β' N g := add_le_add (hB y hy g) (hB' y hy g)
      _ ≤ |B| * gg (max β β') N g + |B'| * gg (max β β') N g := add_le_add
          (mul_le_mul (le_abs_self B) g1 q (abs_nonneg _)) (mul_le_mul (le_abs_self B') g2 q' (abs_nonneg _))
      _ = _ := by ring
end FontaineMazurTheory.Z.P
