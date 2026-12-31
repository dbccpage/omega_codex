import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.CramerFinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CramerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

open GeneralLinearForms.Proofs₂.EisensteinFiniteSeries (blockUnipotent_zero₆ blockDiag_one_one blockUnipotent_mem_maximalCompact₂ map_uni map_blockDiagonal₃ map_blockWeylElement)
variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

def nrc : ℂ →* ℝ := ⟨⟨fun x => ‖x‖, norm_one⟩, norm_mul⟩
theorem hasSumBound_complexNorm : HasSumBound nrc (fun m => (m : ℝ)) := by
  refine ⟨fun x => norm_nonneg x, fun x => norm_neg x, fun _ => Nat.cast_nonneg _, fun ι s f c _ h => ?_⟩
  show ‖∑ j ∈ s, f j‖ ≤ _
  refine (norm_sum_le s f).trans ?_
  simpa using Finset.sum_le_card_nsmul s (fun j => ‖f j‖) c h

def ew (w : InfinitePlace k) : EE k →+* ℂ :=
  if h : w.IsReal then (Complex.ofRealHom).comp ((Pi.evalRingHom (fun _ : {w : InfinitePlace k // w.IsReal} => ℝ) ⟨w, h⟩).comp (RingHom.fst _ _))
  else (Pi.evalRingHom (fun _ : {w : InfinitePlace k // w.IsComplex} => ℂ) ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).comp (RingHom.snd _ _)
def fw (w : InfinitePlace k) : Ad k →+* ℂ := (ew w).comp pinf
theorem norm_ew_eq_normAtPlace (w : InfinitePlace k) (x : EE k) : ‖ew w x‖ = mixedEmbedding.normAtPlace w x := by
  unfold ew
  by_cases h : w.IsReal
  · rw [dif_pos h, mixedEmbedding.normAtPlace_apply_of_isReal h]
    show ‖((x.1 ⟨w, h⟩ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real]
  · rw [dif_neg h, mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)]
    rfl
theorem norm_ew_le_norm (w : InfinitePlace k) (x : EE k) : ‖ew w x‖ ≤ ‖x‖ := by
  unfold ew
  by_cases h : w.IsReal
  · rw [dif_pos h]
    show ‖((x.1 ⟨w, h⟩ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (norm_le_pi_norm x.1 (⟨w, h⟩ : {w : InfinitePlace k // w.IsReal})).trans (norm_fst_le x)
  · rw [dif_neg h]
    exact (norm_le_pi_norm x.2 (⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : {w : InfinitePlace k // w.IsComplex})).trans (norm_snd_le x)
theorem norm_le_of_forall_infinitePlace_le (x : EE k) (c : ℝ) (hc : 0 ≤ c) (h : ∀ w, ‖ew w x‖ ≤ c) : ‖x‖ ≤ c := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_ <;> rw [pi_norm_le_iff_of_nonneg hc]
  · intro w
    have := h w.1
    rw [norm_ew_eq_normAtPlace, mixedEmbedding.normAtPlace_apply_of_isReal w.2] at this
    exact this
  · intro w
    have := h w.1
    rw [norm_ew_eq_normAtPlace, mixedEmbedding.normAtPlace_apply_of_isComplex w.2] at this
    exact this
theorem mixedNorm_eq_prod_infinitePlace (x : EE k) : mixedEmbedding.norm x = ∏ w, ‖ew w x‖ ^ w.mult := by
  rw [mixedEmbedding.norm_apply]
  exact Finset.prod_congr rfl fun w _ => by rw [norm_ew_eq_normAtPlace]

theorem entry_le (A : Matrix (Fin n) (Fin n) (EE k)) (r c : Fin n) : ‖A r c‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun c => ‖A r c‖₊) (fun _ _ => zero_le) (Finset.mem_univ c)).trans
    (Finset.le_sup (f := fun r => ∑ c, ‖A r c‖₊) (Finset.mem_univ r))

theorem P_one (g : G k n) : 1 ≤ ∏ᶠ v, localMatrixSize v (gv v g) :=
  finprod_induction (p := fun x : ℝ => 1 ≤ x) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) fun _ => le_max_left _ _
theorem matrixSize_nonneg₂ (y : GL (Fin n) (EE k)) : 0 ≤ nm y := add_nonneg (norm_nonneg _) (norm_nonneg _)
theorem nm_archComponent_le_height (g : G k n) : nm (glInfiniteComponent g) ≤ hh g := by
  have h1 := P_one g
  have h2 := matrixSize_nonneg₂ (glInfiniteComponent g)
  unfold hh
  nlinarith
theorem finprod_localMatrixSize_le_height (g : G k n) : ∏ᶠ v, localMatrixSize v (gv v g) ≤ hh g := by
  have h1 := P_one g
  have h2 := matrixSize_nonneg₂ (glInfiniteComponent g)
  unfold hh
  nlinarith

theorem real_loc (hmin : EisensteinSums.St_min) (S : Finset (Pl k)) (C₀ : ℝ) (D : BigCellDecomposition₂ k i l) (ξ : Blk (i + l) l → k) (σ : Equiv.Perm (Fin (i + l))) (g : G k (i + l))
    (hD : D.IsAdaptedToPlaces S) (hx : ∀ p, D.x p ∈ box C₀) (he : D.el = rat (wb i l * uni ξ * pm σ) * g) (w : InfinitePlace k) :
    1 ≤ ‖fw w (GeneralLinearGroup.det D.d).val‖ * mu (fun m => (m : ℝ)) i l (max 1 C₀) (hh g) ∧
    ∀ p, ‖fw w (algebraMap k (Ad k) (ξ p))‖ ≤ ‖fw w (GeneralLinearGroup.det D.d).val‖ * mu (fun m => (m : ℝ)) i l (max 1 C₀) (hh g) := by
  have hκ : GeneralLinearGroup.map (fw w) D.κ = 1 := by
    have : GeneralLinearGroup.map (fw w) D.κ = GeneralLinearGroup.map (ew w) (glInfiniteComponent D.κ) := rfl
    rw [this, hD.2.1, map_one]
  have h1 : ∀ r c, nrc ((uni (fw w ∘ D.x) * GeneralLinearGroup.map (fw w) D.κ).val r c) ≤ max 1 C₀ := by
    intro r c
    rw [hκ, mul_one]
    show ‖(1 + blk (fw w ∘ D.x) : Matrix _ _ ℂ) r c‖ ≤ _
    simp only [Matrix.add_apply, Matrix.one_apply, blk, of_apply]
    split_ifs with e1 e2 e2
    · rw [e1] at e2; omega
    · simp
    · rw [zero_add]; exact ((norm_ew_le_norm w _).trans (hx _).1).trans (le_max_right _ _)
    · simp
  have h2 : ∀ r c, nrc (((GeneralLinearGroup.map (fw w) g)⁻¹).val r c) ≤ hh g := by
    intro r c
    have e : ((GeneralLinearGroup.map (fw w) g)⁻¹).val r c = ew w ((glInfiniteComponent g).inv r c) := rfl
    rw [e]
    refine (norm_ew_le_norm w _).trans ((entry_le _ r c).trans (le_trans ?_ (nm_archComponent_le_height g)))
    exact le_add_of_nonneg_left (norm_nonneg _)
  have h0 : 0 ≤ hh g := le_trans (matrixSize_nonneg₂ _) (nm_archComponent_le_height g)
  have h3 := loc (nr := nrc) (θ := fun m => (m : ℝ)) hasSumBound_complexNorm hmin (fw w ∘ D.u) (GeneralLinearGroup.map (fw w) D.a) (GeneralLinearGroup.map (fw w) D.d)
    (uni (fw w ∘ D.x) * GeneralLinearGroup.map (fw w) D.κ) (GeneralLinearGroup.map (fw w) g)⁻¹ (pm σ)⁻¹ (max 1 C₀) (hh g) (le_trans zero_le_one (le_max_left _ _)) h0
    h1 h2 (permMatrix_inv_entry_le_one hasSumBound_complexNorm σ) (fun p => fw w (algebraMap k (Ad k) (ξ p))) (map_bigCell_decomposition_rational_eq (fw w) D ξ σ g he)
  rw [EisensteinFiniteSeries.map_det]
  exact h3

end GeneralLinearForms.Proofs₂.CramerBound
