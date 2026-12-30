import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.LeviVectorFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.Bound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable {m : ℕ}

theorem smooth_wordDeriv₄ (k1 : St_k1) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (Fin n × Fin n × Bool)) : Sm (wordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact (k1 𝕜 n _ _ ih ih).2.2.2.2 _

theorem wdk_smul_add (k1 : St_k1) (k1b : LieDerivativeRules) {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) (w : List (Fin n × Fin n × Bool)) :
    wordDerivative w (c • f + f') = c • wordDerivative w f + wordDerivative w f' := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w (c • f + f')) = c • fld p (wordDerivative w f) + fld p (wordDerivative w f')
    rw [ih]
    exact (k1b 𝕜 n _ _ (smooth_wordDeriv₄ k1 hf w) (smooth_wordDeriv₄ k1 hf' w) _).2.2.2.1 c

theorem unitary_cyclicPermutationMatrix : IsUnitaryGL (sg n : GL (Fin n) 𝕜) := by
  show ((1 : Matrix _ _ 𝕜).submatrix (finRotate n) (Equiv.refl _)) * ((1 : Matrix _ _ 𝕜).submatrix (finRotate n) (Equiv.refl _)).conjTranspose = 1
  rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv]; simp

theorem unitary_inv_mul_upperBlock {k : GL (Fin m) 𝕜} (hk : IsUnitaryGL k) : IsUnitaryGL ((sg (m + 1))⁻¹ * up (Nat.le_succ m) k) :=
  SmoothIwasawaBounds.unitary_mul (SmoothIwasawaBounds.unitary_inv₂ unitary_cyclicPermutationMatrix) (TelescopingExponentProduct₂.unitary_up k hk)

theorem norm_modulusPow_det_of_unitary {k : GL (Fin m) 𝕜} (hk : IsUnitaryGL k) (s : ℂ) : ‖mp k.val.det s‖ = 1 := by
  have h := congrArg Matrix.det hk
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, RCLike.star_def, RCLike.mul_conj] at h
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by exact_mod_cast h
  have h3 : ‖k.val.det‖ = 1 := by
    have := norm_nonneg k.val.det
    nlinarith
  rw [JacquetRestrictionBound.mp_norm, md, h3]; simp

theorem Sm_kp_smul_add_fld_lf (k1 : St_k1) {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : Sm G) (p : Fin m × Fin m × Bool) : Sm (kp 𝕜 p • G + fld (lf p) G) :=
  (k1 𝕜 (m + 1) _ _ hG ((k1 𝕜 (m + 1) _ _ hG hG).2.2.2.2 _)).2.2.1 _

theorem exists_PBk_r0_const_mul (k1 : St_k1) (k1b : LieDerivativeRules) (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ G : GL (Fin (m + 1)) 𝕜 → ℂ, Sm G → ∀ B, PBk N G B → PBk N (r0 G) (C * B) := by
  have base : ∀ (N : ℕ) (G : GL (Fin (m + 1)) 𝕜 → ℂ) B, PBk N G B → ∀ k, IsUnitaryGL k → ‖r0 G k‖ ≤ B := by
    intro N G B hB k hk
    rw [r0, norm_mul, norm_modulusPow_det_of_unitary hk, mul_one]
    exact hB [] (Nat.zero_le _) _ (unitary_inv_mul_upperBlock hk)
  induction N with
  | zero =>
    refine ⟨1, le_rfl, fun G _ B hB w hw k hk => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), one_mul]
    exact base 0 G B hB k hk
  | succ N ih =>
    obtain ⟨C, C1, hC⟩ := ih
    set K : ℝ := ∑ p : Fin m × Fin m × Bool, ‖kp 𝕜 p‖ with hK
    have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨C * (K + 1), by nlinarith, fun G hG B hB w hw k hk => ?_⟩
    have B0 : 0 ≤ B := JacquetIntegralBound₂.nonneg_of_PBk hB
    rcases List.eq_nil_or_concat w with rfl | ⟨w', p, rfl⟩
    · refine (base _ G B hB k hk).trans ?_
      have : 1 ≤ C * (K + 1) := by nlinarith
      nlinarith
    · rw [List.concat_eq_append] at hw ⊢
      rw [CellWordDerivatives.wordDeriv_concat, fld_r0 hG]
      have hw' : w'.length ≤ N := by simpa using hw
      have hp : ‖kp 𝕜 p‖ ≤ K := Finset.single_le_sum (f := fun p : Fin m × Fin m × Bool => ‖kp 𝕜 p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
      have hG' : PBk N (kp 𝕜 p • G + fld (lf p) G) ((K + 1) * B) := by
        intro v hv x hx
        rw [wdk_smul_add k1 k1b hG (f' := fld (lf p) G) ((k1 𝕜 (m + 1) _ _ hG hG).2.2.2.2 _), Pi.add_apply, Pi.smul_apply, ← CellWordDerivatives.wordDeriv_concat]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        have a1 := hB v (hv.trans (Nat.le_succ _)) x hx
        have a2 := hB (v ++ [lf p]) (by simpa using hv) x hx
        have := mul_le_mul hp a1 (norm_nonneg _) K0
        linarith
      have := hC _ (Sm_kp_smul_add_fld_lf k1 hG p) _ hG' w' hw' k hk
      linarith

theorem cont_up : Continuous fun h : GL (Fin m) 𝕜 => up (Nat.le_succ m) h := by
  unfold up
  refine Continuous.units_map _ ?_
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)

theorem hs_r0 (k1 : St_k1) (hs : JacquetFunctionals.St_hs) (F : ℂ → GL (Fin (m + 1)) 𝕜 → ℂ) (hF : HS F) : HS fun s => r0 (F s) := by
  refine ⟨fun w => ?_, fun s => Sm_r0_of_Sm k1 (hF.2 s)⟩
  induction w using List.reverseRecOn generalizing F with
  | nil =>
    refine ⟨fun x => ((hF.1 []).1 _).mul_const _, ?_⟩
    have c1 : Continuous fun p : ℂ × GL (Fin m) 𝕜 => (p.1, (sg (m + 1))⁻¹ * up (Nat.le_succ m) p.2) :=
      continuous_fst.prodMk (continuous_const.mul (cont_up.comp continuous_snd))
    exact ((hF.1 []).2.comp c1).mul ((JacquetTaylorDividedDifference.continuous_of_smooth_generalLinearGroup (smooth_modulusPow_det₂ (1 / 2))).comp continuous_snd)
  | append_singleton w p ih =>
    have h1 : HS fun s => kp 𝕜 p • F s + fld (lf p) (F s) :=
      (hs 𝕜 (m + 1) F (fun s => fld (lf p) (F s)) (fun _ => kp 𝕜 p) hF ((hs 𝕜 (m + 1) F F (fun _ => 0) hF hF (differentiable_const _)).2.1 _) (differentiable_const _)).1
    have := ih _ h1
    simpa only [CellWordDerivatives.wordDeriv_concat, fld_r0 (hF.2 _)] using this

end GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
