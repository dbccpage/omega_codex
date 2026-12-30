import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.OpenCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RestrictionUnitaryPointBound
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies GeneralLinearForms.Proofs₂.RestrictionLieDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ι'" => inc 𝕜 (n + 1) n

def NormalisedRestriction (o : GL (Fin (n + 1)) 𝕜) (G : GL (Fin (n + 1)) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := (fun h : GL (Fin n) 𝕜 => G (up (Nat.le_succ n) h * o)) * md' (-1 / 2)

theorem Sm_Ro_of_Sm {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (o : GL (Fin (n + 1)) 𝕜) : Sm (NormalisedRestriction o G) := smooth_mul_of_smooth (smooth_comp_upperBlock_mul hG _) (Sm_md₂ _)

theorem li_Ro_eq {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (o : GL (Fin (n + 1)) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    li X (NormalisedRestriction o G) = li X (md' (𝕜 := 𝕜) (-1 / 2)) 1 • NormalisedRestriction o G + NormalisedRestriction o (li (ConjugatedBlockEmbedding o X) G) := by
  unfold NormalisedRestriction
  rw [li_mul_eq_leibniz (smooth_comp_upperBlock_mul hG _) (Sm_md₂ _), li_comp_up_mul_eq_li_Yp hG]
  conv_lhs => rw [li_md_eq]
  funext h
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem Ro_sum_smul (o : GL (Fin (n + 1)) 𝕜) {ι : Type} (S : Finset ι) (c : ι → ℂ) (G : ι → GL (Fin (n + 1)) 𝕜 → ℂ) : NormalisedRestriction o (∑ i ∈ S, c i • G i) = ∑ i ∈ S, c i • NormalisedRestriction o (G i) := by
  funext h
  simp only [NormalisedRestriction, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inc_conj : (ι')ᴴ = (ι')ᵀ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, inc, of_apply]
  split_ifs <;> simp

theorem unitary_upperBlock (h : GL (Fin n) 𝕜) (hh : IsUnitaryGL h) : IsUnitaryGL (up (Nat.le_succ n) h) := by
  have hinv : (h⁻¹).val = h.valᴴ := GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.inv_eq hh
  have e : (up (Nat.le_succ n) h).valᴴ = (up (Nat.le_succ n) h⁻¹).val := by
    rw [up_val, up_val, hinv, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, inc_conj, ← inc_conj, Matrix.conjTranspose_conjTranspose, inc_conj, Matrix.mul_assoc]
  unfold IsUnitaryGL
  rw [e, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem detModulusPow_eq_one_of_unitary (h : GL (Fin n) 𝕜) (hh : IsUnitaryGL h) (s : ℂ) : md' s h = 1 := by
  have h1 : ‖h.val.det‖ = 1 := by
    have := congrArg Matrix.det hh
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, RCLike.star_def, RCLike.mul_conj] at this
    have h2 : ‖h.val.det‖ ^ 2 = 1 := by exact_mod_cast this
    have h3 : (‖h.val.det‖ - 1) * (‖h.val.det‖ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · linarith [norm_nonneg h.val.det]
  unfold md' mp md
  rw [h1]; simp

theorem norm_Yp_single_apply_le (o : GL (Fin (n + 1)) 𝕜) (ho : IsUnitaryGL o) (q : Fin n × Fin n × Bool) (a b : Fin (n + 1)) :
    ‖ConjugatedBlockEmbedding o (single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1)) a b‖ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 * 1) * 1) := by
  unfold ConjugatedBlockEmbedding
  have hb := GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.bn1 ho
  rw [GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation.inc_single]
  refine mul_entry_le _ _ _ _ (by positivity) (mul_entry_le _ _ 1 1 zero_le_one (fun i j => (hb i j).2) fun i j => ?_) (fun i j => (hb i j).1) a b
  rw [Matrix.single_apply]
  split_ifs
  · exact norm_unit true
  · exact norm_unit false
  · simp

theorem step (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G : GL (Fin (n + 1)) 𝕜 → ℂ, Sm G → ∀ B, PBk N G B → ∀ o : GL (Fin (n + 1)) 𝕜, IsUnitaryGL o → PBk N (NormalisedRestriction o G) (C * B) := by
  induction N with
  | zero =>
    refine ⟨1, zero_le_one, fun G _ B hB o ho w hw x hx => ?_⟩
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    show ‖G (up (Nat.le_succ n) x * o) * md' (-1 / 2) x‖ ≤ _
    rw [detModulusPow_eq_one_of_unitary x hx, mul_one, one_mul]
    exact hB [] le_rfl _ (GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.unitary_mul (unitary_upperBlock x hx) ho)
  | succ N ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set c : ℝ := ∑ q : Fin n × Fin n × Bool, ‖li (single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1)) (md' (𝕜 := 𝕜) (n := n) (-1 / 2)) 1‖ with hc
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set K : ℝ := (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool) : ℝ) with hK
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    set η : ℝ := ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 * 1) * 1) with hη
    have hη0 : 0 ≤ η := by positivity
    refine ⟨C + c * C + K * (η * C), by positivity, fun G hG B hB o ho w hw x hx => ?_⟩
    have hB0 := derivBound_nonneg₂ hB
    have e0 : (C + c * C + K * (η * C)) * B = C * B + c * (C * B) + K * (η * (C * B)) := by ring
    rw [e0]
    have hCB : 0 ≤ C * B := by positivity
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, q, rfl⟩
    · have := hC G hG B (derivBound_mono_order (Nat.le_succ N) hB) o ho [] (Nat.zero_le _) x hx
      have h1 : 0 ≤ c * (C * B) := by positivity
      have h2 : 0 ≤ K * (η * (C * B)) := by positivity
      linarith
    · have hw' : w.length ≤ N := by simp at hw; omega
      set X : Matrix (Fin n) (Fin n) 𝕜 := single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) with hX
      have e : wordDerivative (w ++ [q]) (NormalisedRestriction o G) = li X (md' (𝕜 := 𝕜) (-1 / 2)) 1 • wordDerivative w (NormalisedRestriction o G) + ∑ p : Fin (n + 1) × Fin (n + 1) × Bool, ((LieDerivativeTranslation.co p (ConjugatedBlockEmbedding o X) : ℝ) : ℂ) • wordDerivative w (NormalisedRestriction o (fld p G)) := by
        rw [wordDeriv_concat₂]
        show wordDerivative w (li X (NormalisedRestriction o G)) = _
        rw [li_Ro_eq hG, wordDeriv_smul_add₂ (Sm_Ro_of_Sm hG o) (Sm_Ro_of_Sm (Sm_li_of_Sm hG _) o), lieDeriv_eq_sum_smul_basisField hG, Ro_sum_smul, (Sm_sum_and_wdk_sum_smul _ _ _ fun p => Sm_Ro_of_Sm (Sm_fld_of_Sm₂ hG p) o).2 w]
      rw [e]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have t1 := hC G hG B (derivBound_mono_order (Nat.le_succ N) hB) o ho w hw' x hx
      have t0 : ‖li X (md' (𝕜 := 𝕜) (n := n) (-1 / 2)) 1‖ ≤ c :=
        Finset.single_le_sum (f := fun q : Fin n × Fin n × Bool => ‖li (single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1)) (md' (𝕜 := 𝕜) (n := n) (-1 / 2)) 1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
      have t2 : ‖∑ p : Fin (n + 1) × Fin (n + 1) × Bool, ((LieDerivativeTranslation.co p (ConjugatedBlockEmbedding o X) : ℝ) : ℂ) * wordDerivative w (NormalisedRestriction o (fld p G)) x‖ ≤ K * (η * (C * B)) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => η * (C * B)) fun p _ => ?_).trans (by simp [hK])
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((co_le p _).trans (norm_Yp_single_apply_le o ho q _ _)) (hC _ (Sm_fld_of_Sm₂ hG p) B (derivBound_basisField hB p) o ho w hw' x hx) (norm_nonneg _) hη0
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have t3 := mul_le_mul t0 t1 (norm_nonneg _) hc0
      linarith

theorem main : St_k1 → LieDerivativeRules → St_k2 → RestrictionSmoothNormBound := by
  intro _ _ _ 𝕜 _ n N
  obtain ⟨C, _, hC⟩ := step (𝕜 := 𝕜) (n := n) N
  exact ⟨C, fun G hG B hB o ho => hC G hG B hB o ho⟩

end GeneralLinearForms.Proofs₂.RestrictionUnitaryPointBound
