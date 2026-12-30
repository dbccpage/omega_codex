import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.HeightIntegrability
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
open AutomorphicRepresentationsGL.Loc (tri_ne mem_unitaryMaximalCompact)
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.Lr (G MaximalCompactGL dI)
open LocalHarmonicAnalysis.Lr.B (dI_triangular_mul_compact)
open ArchimedeanWhittakerTheory.Jac (uG unitriangularOf_val sU St_sU strictUpper_apply AboveDiagonalIndex₃)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def dd (t : Fin n → ℝ) : G 𝕜 n :=
  ⟨diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜), diagonal fun i => ((Real.exp (-t i) : ℝ) : 𝕜),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp⟩
theorem dd_val_eq_diagonal (t : Fin n → ℝ) : (dd t : G 𝕜 n).val = diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜) := rfl
theorem expDiagonal_add (s t : Fin n → ℝ) : (dd (s + t) : G 𝕜 n) = dd s * dd t := Units.ext (by
  rw [Units.val_mul, dd_val_eq_diagonal, dd_val_eq_diagonal, dd_val_eq_diagonal, diagonal_mul_diagonal]; congr 1; ext i
  rw [← RCLike.ofReal_mul, ← Real.exp_add]; rfl)
theorem expDiagonal_zero₄ : (dd 0 : G 𝕜 n) = 1 := Units.ext (by
  rw [dd_val_eq_diagonal, Units.val_one, ← diagonal_one]; congr 1; ext i; simp)
theorem dd_neg_eq_inv (t : Fin n → ℝ) : (dd (-t) : G 𝕜 n) = (dd t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← expDiagonal_add, neg_add_cancel, expDiagonal_zero₄])
theorem continuous_expDiagonal₃ : Continuous (dd : (Fin n → ℝ) → G 𝕜 n) :=
  LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 (by
    show Continuous fun t : Fin n → ℝ => diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜)
    refine continuous_matrix fun a b => ?_
    by_cases h : a = b
    · subst h; simp only [diagonal_apply_eq]
      exact RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply a))
    · simp only [diagonal_apply_ne _ h]; exact continuous_const)
theorem uni_tri {u : G 𝕜 n} (hu : UniT u) : u.val.BlockTriangular id := fun a b h => by
  have h' : b < a := h
  rw [hu a b h'.le, Matrix.one_apply_ne h'.ne']
theorem blockTriangular_unipotent_mul_expDiagonal {u : G 𝕜 n} (hu : UniT u) (t : Fin n → ℝ) : (u * dd t).val.BlockTriangular id := by
  rw [Units.val_mul]; exact (uni_tri hu).mul (blockTriangular_diagonal _)
theorem unipotent_mul_expDiagonal_apply_diag {u : G 𝕜 n} (hu : UniT u) (t : Fin n → ℝ) (a) : (u * dd t).val a a = ((Real.exp (t a) : ℝ) : 𝕜) := by
  rw [Units.val_mul, dd_val_eq_diagonal, mul_diagonal, hu a a le_rfl]; simp
theorem dI_unipotent_mul_dd_mul_compact {u k : G 𝕜 n} (hu : UniT u) (t : Fin n → ℝ) (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (u * dd t * k) a = Real.exp (t a) := by
  rw [dI_triangular_mul_compact (blockTriangular_unipotent_mul_expDiagonal hu t) hk, unipotent_mul_expDiagonal_apply_diag hu, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem diag_K (a : Fin n → 𝕜) (ne : ∀ i, a i ≠ 0) :
    ∃ s ∈ MaximalCompactGL 𝕜 n, ((dd fun i => Real.log ‖a i‖) * s : G 𝕜 n).val = diagonal a := by
  have nr : ∀ i, ((‖a i‖ : ℝ) : 𝕜) ≠ 0 := fun i => RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne i))
  refine ⟨⟨diagonal fun i => a i / ((‖a i‖ : ℝ) : 𝕜), diagonal fun i => ((‖a i‖ : ℝ) : 𝕜) / a i, ?_, ?_⟩, mem_unitaryMaximalCompact.2 ?_, ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; field_simp [ne i, nr i]
  · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; field_simp [ne i, nr i]
  · show (diagonal fun i => a i / ((‖a i‖ : ℝ) : 𝕜))ᴴ * diagonal (fun i => a i / ((‖a i‖ : ℝ) : 𝕜)) = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    have q : (starRingEnd 𝕜) (a i) * a i = ((‖a i‖ : ℝ) : 𝕜) ^ 2 := by
      rw [mul_comm, RCLike.mul_conj]
    simp only [Pi.star_apply, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
    rw [div_mul_div_comm, q, sq]; exact div_self (mul_ne_zero (nr i) (nr i))
  · show ((dd fun i => Real.log ‖a i‖) : G 𝕜 n).val * diagonal (fun i => a i / ((‖a i‖ : ℝ) : 𝕜)) = _
    rw [dd_val_eq_diagonal, diagonal_mul_diagonal]; congr 1; ext i
    have p := norm_pos_iff.2 (ne i)
    rw [Real.exp_log p]; field_simp [nr i]
theorem exists_iwasawa_positive_torus (g : G 𝕜 n) : ∃ u k : G 𝕜 n, UniT u ∧ k ∈ MaximalCompactGL 𝕜 n ∧ g = u * dd (fun i => Real.log (dI g i)) * k := by
  obtain ⟨b, k, hk, hb, e⟩ := iwasawa_decomposition₂ g
  have ne : ∀ i, b.val i i ≠ 0 := tri_ne hb
  obtain ⟨s, sK, Av⟩ := diag_K (fun i => b.val i i) ne
  obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, t = fun i => Real.log ‖b.val i i‖ := ⟨_, rfl⟩
  rw [← ht] at Av
  obtain ⟨u, ua⟩ : ∃ u, u * (dd t * s) = b := ⟨_, inv_mul_cancel_right _ _⟩
  have hA : (u.val * diagonal fun i => b.val i i) = b.val := by rw [← Av, ← Units.val_mul, ua]
  have uv : ∀ i j, u.val i j * b.val j j = b.val i j := fun i j => by
    rw [← mul_diagonal (d := fun i => b.val i i) u.val i j, hA]
  have hu : UniT u := fun i j l => by
    rcases l.lt_or_eq with l | rfl
    · have z : b.val i j = 0 := hb l
      have := uv i j
      rw [z] at this
      rw [Matrix.one_apply_ne l.ne', (mul_eq_zero.1 this).resolve_right (ne j)]
    · have := uv j j
      rw [Matrix.one_apply_eq]
      exact mul_right_cancel₀ (ne j) (by rw [this, one_mul])
  have e2 : g = u * dd t * (s * k) := by
    rw [e, mul_assoc u, ← mul_assoc _ s k, ← mul_assoc u, ua]
  have e3 : (fun i => Real.log (dI g i)) = t := funext fun i => by
    rw [e2, dI_unipotent_mul_dd_mul_compact hu t (mul_mem sK hk), Real.log_exp]
  refine ⟨u, s * k, hu, mul_mem sK hk, ?_⟩
  rw [e3]; exact e2
theorem expDiagonal_conj_unipotent (t : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → 𝕜) :
    (dd t : G 𝕜 n) * uG y * (dd t)⁻¹ = uG fun p => ((Real.exp (t p.1.1 - t p.1.2) : ℝ) : 𝕜) * y p := by
  apply Units.ext
  rw [← dd_neg_eq_inv, Units.val_mul, Units.val_mul, dd_val_eq_diagonal, dd_val_eq_diagonal, unitriangularOf_val, unitriangularOf_val]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.add_apply, sU, Pi.neg_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Matrix.one_apply_ne h.ne, dif_pos h, dif_pos h, zero_add, zero_add, sub_eq_add_neg, Real.exp_add]
    push_cast; ring
  · simp only [lt_irrefl, dite_false, add_zero, Matrix.one_apply_eq, mul_one]
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp
  · rw [Matrix.one_apply_ne h.ne', dif_neg h.not_gt, dif_neg h.not_gt]; simp
end loc
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
open AutomorphicRepresentationsGL.Loc (tri_ne mem_unitaryMaximalCompact)
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.Lr (G MaximalCompactGL dI)
open LocalHarmonicAnalysis.Lr.B (dI_triangular_mul_compact)
open ArchimedeanWhittakerTheory.Jac (blockEmbedding_castSucc_castSucc blockEmbedding_castSucc_last blockEmbedding_last_castSucc blockEmbedding_last_last)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem dI_dd_mul_eq_exp_mul (t : Fin n → ℝ) (g : G 𝕜 n) (a) : dI (dd t * g) a = Real.exp (t a) * dI g a := by
  have hb : (dd t : G 𝕜 n).val.BlockTriangular id := by rw [dd_val_eq_diagonal]; exact blockTriangular_diagonal _
  rw [LocalHarmonicAnalysis.Lr.L.dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext hb, dd_val_eq_diagonal, diagonal_apply_eq, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem embM_H (M : Matrix (Fin n) (Fin n) 𝕜) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) M)ᴴ = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) Mᴴ := by
  ext a b
  rw [conjTranspose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  by_cases h : a.val < n ∧ b.val < n
  · rw [dif_pos h.symm, dif_pos h]; rfl
  · rw [dif_neg (fun e => h e.symm), dif_neg h]
    by_cases e : a = b
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (Ne.symm e)]; simp
theorem emb_K {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ k ∈ MaximalCompactGL 𝕜 (n + 1) := mem_unitaryMaximalCompact.2 (by
  have e : (k⁻¹).val = k.valᴴ := by
    have := mem_unitaryMaximalCompact.1 hk
    exact (Units.inv_eq_of_mul_eq_one_left this)
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, embM_H, ← e, ← LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val n.le_succ, ← LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val n.le_succ, ← Units.val_mul, ← map_mul]
  simp)
theorem emb_tri {b : G 𝕜 n} (hb : b.val.BlockTriangular id) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ b).val.BlockTriangular id := fun a c h => by
  have h' : c < a := h
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs with q
  · exact hb (show (⟨c, q.2⟩ : Fin n) < ⟨a, q.1⟩ from h')
  · exact Matrix.one_apply_ne h'.ne'
theorem iwasawaDiagonal_embedding (g : G 𝕜 n) : (∀ i : Fin n, dI (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) i.castSucc = dI g i) ∧
    dI (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) (Fin.last n) = 1 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [map_mul]
  refine ⟨fun i => ?_, ?_⟩
  · rw [dI_triangular_mul_compact (emb_tri hb) (emb_K hk), dI_triangular_mul_compact hb hk, blockEmbedding_castSucc_castSucc]
  · rw [dI_triangular_mul_compact (emb_tri hb) (emb_K hk), blockEmbedding_last_last, norm_one]
def hs (M : Matrix (Fin n) (Fin n) 𝕜) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2
theorem hs_nonneg (M : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ hs M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
theorem hs_eq (M : Matrix (Fin n) (Fin n) 𝕜) : ((hs M : ℝ) : 𝕜) = trace (M * Mᴴ) := by
  simp only [hs, trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.ofReal_sum, RCLike.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj]
theorem hs_mul {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (M : Matrix (Fin n) (Fin n) 𝕜) : hs (M * k.val) = hs M := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have h := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 hk)
  rw [hs_eq, hs_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.val, h, Matrix.one_mul]
theorem mul_hs {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (M : Matrix (Fin n) (Fin n) 𝕜) : hs (k.val * M) = hs M := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have h := mem_unitaryMaximalCompact.1 hk
  rw [hs_eq, hs_eq, conjTranspose_mul, show k.val * M * (Mᴴ * k.valᴴ) = k.val * (M * Mᴴ * k.valᴴ) by simp only [Matrix.mul_assoc],
    trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]
theorem norm_le_hs (M : Matrix (Fin n) (Fin n) 𝕜) : ‖M‖ ≤ n + hs M := by
  have h0 := hs_nonneg M
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ (⟨n + hs M, by positivity⟩ : NNReal) := Finset.sup_le fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    simp only [NNReal.coe_sum, NNReal.coe_mk]
    have a : ∀ j, (‖M i j‖₊ : ℝ) ≤ 1 + ‖M i j‖ ^ 2 := fun j => by
      rw [coe_nnnorm]; nlinarith [sq_nonneg (‖M i j‖ - 1), norm_nonneg (M i j)]
    calc ∑ j, (‖M i j‖₊ : ℝ) ≤ ∑ j, (1 + ‖M i j‖ ^ 2) := Finset.sum_le_sum fun j _ => a j
      _ = n + ∑ j, ‖M i j‖ ^ 2 := by simp [Finset.sum_add_distrib]
      _ ≤ n + hs M := by
        gcongr
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
  exact_mod_cast this
theorem hs_cont : Continuous (hs : Matrix (Fin n) (Fin n) 𝕜 → ℝ) := by
  unfold hs
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_id.matrix_elem i j).norm).pow 2
end loc
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL dI)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev E (K : Type) [Field K] [NumberField K] (n : ℕ) := (RP K → Fin n → ℝ) × (CP K → Fin n → ℝ)
def tt (y : E K n) : ArchimedeanGL₃ K n := (fun w => dd (y.1 w), fun w => dd (y.2 w))
def lg (g : ArchimedeanGL₃ K n) : E K n := (fun w i => Real.log (dI (g.1 w) i), fun w i => Real.log (dI (g.2 w) i))
theorem tt_add (y z : E K n) : tt (y + z) = tt y * tt z :=
  Prod.ext (funext fun w => expDiagonal_add _ _) (funext fun w => expDiagonal_add _ _)
theorem tt_zero : tt (0 : E K n) = 1 := Prod.ext (funext fun w => expDiagonal_zero₄) (funext fun w => expDiagonal_zero₄)
theorem tt_neg (y : E K n) : tt (-y) = (tt y)⁻¹ := Prod.ext (funext fun w => dd_neg_eq_inv _) (funext fun w => dd_neg_eq_inv _)
theorem tt_cont : Continuous (tt : E K n → ArchimedeanGL₃ K n) :=
  (continuous_pi fun w => continuous_expDiagonal₃.comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w => continuous_expDiagonal₃.comp ((continuous_apply w).comp continuous_snd))
theorem mem_archimedeanMaximalCompact_iff {k : ArchimedeanGL₃ K n} : k ∈ ArchimedeanMaximalCompact₂ K n ↔ (∀ w, k.1 w ∈ MaximalCompactGL ℝ n) ∧ ∀ w, k.2 w ∈ MaximalCompactGL ℂ n :=
  ⟨fun h => ⟨fun w => h.1 w (mem_univ _), fun w => h.2 w (mem_univ _)⟩, fun h => ⟨fun w _ => h.1 w, fun w _ => h.2 w⟩⟩
theorem exists_archimedean_iwasawa (g : ArchimedeanGL₃ K n) : ∃ u k : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ k ∈ ArchimedeanMaximalCompact₂ K n ∧ g = u * tt (lg g) * k := by
  choose u1 k1 a1 b1 c1 using fun w => exists_iwasawa_positive_torus (g.1 w)
  choose u2 k2 a2 b2 c2 using fun w => exists_iwasawa_positive_torus (g.2 w)
  exact ⟨(u1, u2), (k1, k2), ⟨a1, a2⟩, mem_archimedeanMaximalCompact_iff.2 ⟨b1, b2⟩, Prod.ext (funext c1) (funext c2)⟩
theorem logIwasawa_unipotent_mul {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : lg (u * g) = lg g :=
  Prod.ext (funext fun w => funext fun i => congrArg Real.log (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.iwasawaDiagonal_unipotent_mul (hu.1 w) _ i))
    (funext fun w => funext fun i => congrArg Real.log (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.iwasawaDiagonal_unipotent_mul (hu.2 w) _ i))
theorem lg_mul_of_mem_Kc (g : ArchimedeanGL₃ K n) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : lg (g * k) = lg g :=
  Prod.ext (funext fun w => funext fun i => congrArg Real.log (LocalHarmonicAnalysis.Lr.L.dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ ((mem_archimedeanMaximalCompact_iff.1 hk).1 w) i))
    (funext fun w => funext fun i => congrArg Real.log (LocalHarmonicAnalysis.Lr.L.dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ ((mem_archimedeanMaximalCompact_iff.1 hk).2 w) i))
theorem lg_tt_mul_eq_add (y : E K n) (g : ArchimedeanGL₃ K n) : lg (tt y * g) = y + lg g :=
  Prod.ext (funext fun w => funext fun i => by
      show Real.log (dI (dd (y.1 w) * g.1 w) i) = y.1 w i + Real.log (dI (g.1 w) i)
      rw [dI_dd_mul_eq_exp_mul, Real.log_mul (Real.exp_pos _).ne' (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).ne', Real.log_exp])
    (funext fun w => funext fun i => by
      show Real.log (dI (dd (y.2 w) * g.2 w) i) = y.2 w i + Real.log (dI (g.2 w) i)
      rw [dI_dd_mul_eq_exp_mul, Real.log_mul (Real.exp_pos _).ne' (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).ne', Real.log_exp])
theorem logIwasawa_one : lg (1 : ArchimedeanGL₃ K n) = 0 :=
  Prod.ext (funext fun w => funext fun i => by
      show Real.log (dI (1 : GL (Fin n) ℝ) i) = 0
      rw [LocalHarmonicAnalysis.Lr.L.iwasawaDiag_one LocalHarmonicAnalysis.Lr.ext, Real.log_one])
    (funext fun w => funext fun i => by
      show Real.log (dI (1 : GL (Fin n) ℂ) i) = 0
      rw [LocalHarmonicAnalysis.Lr.L.iwasawaDiag_one LocalHarmonicAnalysis.Lr.ext, Real.log_one])
theorem continuous_logIwasawa : Continuous (lg : ArchimedeanGL₃ K n → E K n) :=
  (continuous_pi fun w => continuous_pi fun i => (((LocalHarmonicAnalysis.Lr.L.continuous_dI LocalHarmonicAnalysis.Lr.ext i).comp ((continuous_apply w).comp continuous_fst)).log
      fun g => (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).ne')).prodMk
    (continuous_pi fun w => continuous_pi fun i => (((LocalHarmonicAnalysis.Lr.L.continuous_dI LocalHarmonicAnalysis.Lr.ext i).comp ((continuous_apply w).comp continuous_snd)).log
      fun g => (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).ne'))
def hT (g : ArchimedeanGL₃ K n) : ℝ := (∑ w, hs (g.1 w).val) + ∑ w, hs (g.2 w).val
def hB (g : ArchimedeanGL₃ K n) : ℝ := 1 + hT g + hT g⁻¹
theorem hT_nonneg (g : ArchimedeanGL₃ K n) : 0 ≤ hT g :=
  add_nonneg (Finset.sum_nonneg fun _ _ => hs_nonneg _) (Finset.sum_nonneg fun _ _ => hs_nonneg _)
theorem hB_pos (g : ArchimedeanGL₃ K n) : 0 < hB g := by have := hT_nonneg g; have := hT_nonneg g⁻¹; unfold hB; linarith
theorem hT_mul (g : ArchimedeanGL₃ K n) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : hT (g * k) = hT g := by
  obtain ⟨a, b⟩ := mem_archimedeanMaximalCompact_iff.1 hk
  unfold hT
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · exact hs_mul (a w) _
  · exact hs_mul (b w) _
theorem mul_hT (g : ArchimedeanGL₃ K n) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : hT (k * g) = hT g := by
  obtain ⟨a, b⟩ := mem_archimedeanMaximalCompact_iff.1 hk
  unfold hT
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · exact mul_hs (a w) _
  · exact mul_hs (b w) _
theorem inv_mem_archimedeanMaximalCompact {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : k⁻¹ ∈ ArchimedeanMaximalCompact₂ K n := by
  obtain ⟨a, b⟩ := mem_archimedeanMaximalCompact_iff.1 hk
  exact mem_archimedeanMaximalCompact_iff.2 ⟨fun w => inv_mem (a w), fun w => inv_mem (b w)⟩
theorem hB_mul_of_mem_Kc (g : ArchimedeanGL₃ K n) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : hB (g * k) = hB g := by
  unfold hB
  rw [hT_mul g hk, _root_.mul_inv_rev, mul_hT _ (inv_mem_archimedeanMaximalCompact hk)]
theorem hT_cont : Continuous (hT : ArchimedeanGL₃ K n → ℝ) := by
  unfold hT
  refine Continuous.add (continuous_finsetSum _ fun w _ => ?_) (continuous_finsetSum _ fun w _ => ?_)
  · exact hs_cont.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst))
  · exact hs_cont.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_snd))
theorem continuous_hB : Continuous (hB : ArchimedeanGL₃ K n → ℝ) :=
  (continuous_const.add hT_cont).add (hT_cont.comp continuous_inv)
theorem norm_le_hT (g : ArchimedeanGL₃ K n) : ‖rI g‖ ≤ n + hT g := by
  have h0 := hT_nonneg g
  have a1 : 0 ≤ ∑ w, hs (g.1 w).val := Finset.sum_nonneg fun _ _ => hs_nonneg _
  have a2 : 0 ≤ ∑ w, hs (g.2 w).val := Finset.sum_nonneg fun _ _ => hs_nonneg _
  have p : (0 : ℝ) ≤ n + hT g := by positivity
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg p).2 fun w => (norm_le_hs _).trans ?_
    have := Finset.single_le_sum (f := fun w => hs (g.1 w).val) (fun _ _ => hs_nonneg _) (Finset.mem_univ w)
    show (n : ℝ) + hs (g.1 w).val ≤ _
    unfold hT; linarith
  · refine (pi_norm_le_iff_of_nonneg p).2 fun w => (norm_le_hs _).trans ?_
    have := Finset.single_le_sum (f := fun w => hs (g.2 w).val) (fun _ _ => hs_nonneg _) (Finset.mem_univ w)
    show (n : ℝ) + hs (g.2 w).val ≤ _
    unfold hT; linarith
theorem height_le_mul_hB (g : ArchimedeanGL₃ K n) : ArchimedeanWhittakerTheory.ht g ≤ (1 + 2 * n) * hB g := by
  have a := norm_le_hT g
  have b := norm_le_hT g⁻¹
  have c := hT_nonneg g
  have d := hT_nonneg g⁻¹
  unfold ArchimedeanWhittakerTheory.ht hB
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_nonneg this c, mul_nonneg this d]
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Module
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open ArchimedeanWhittakerTheory.Jac (uG AboveDiagonalIndex₃ ArchimedeanUnipotentCoordinates unipotentOfCoordinates₃ eY lY haar_eq lintegral_unipotentCoordinateMeasure)
theorem map_pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (T : ∀ i, X i → X i) (hT : ∀ i, Measurable (T i)) (c : ι → ℝ≥0) (c0 : ∀ i, c i ≠ 0) (h : ∀ i, (μ i).map (T i) = c i • μ i) :
    (Measure.pi μ).map (fun x i => T i (x i)) = (∏ i, c i) • Measure.pi μ := by
  have Φm : Measurable fun (x : ∀ i, X i) i => T i (x i) := CompatibilityTheory.measurable_pi_lambda _ fun i => (hT i).comp (measurable_pi_apply i)
  have C0 : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => c0 i
  have key : Measure.pi μ = (∏ i, c i)⁻¹ • (Measure.pi μ).map (fun x i => T i (x i)) := Measure.pi_eq fun s hs => by
    rw [Measure.smul_apply, Measure.map_apply Φm (MeasurableSet.univ_pi hs)]
    have e : (fun (x : ∀ i, X i) i => T i (x i)) ⁻¹' (Set.pi univ s) = Set.pi univ fun i => T i ⁻¹' s i := by
      ext x; simp [Set.mem_pi]
    have q : ∀ i, μ i (T i ⁻¹' s i) = c i * μ i (s i) := fun i => by
      rw [← Measure.map_apply (hT i) (hs i), h]; rfl
    rw [e, Measure.pi_pi]
    simp only [q, Finset.prod_mul_distrib]
    rw [ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul, inv_mul_cancel₀ C0]
    simp
  conv_rhs => rw [key]
  rw [smul_smul, mul_inv_cancel₀ C0, one_smul]
theorem sc_pi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F) [μ₀.IsAddHaarMeasure] {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) :
    Measure.map (fun (Y : ι → κ → F) w p => Real.exp (a w p) • Y w p) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ₀) =
      ENNReal.ofReal (Real.exp (-(finrank ℝ F * ∑ w, ∑ p, a w p))) • Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ₀ := by
  have m1 : ∀ (w) (p), Measurable fun y : F => Real.exp (a w p) • y := fun _ _ => (continuous_const_smul _).measurable
  have h1 : ∀ w p, (μ₀).map (fun y : F => Real.exp (a w p) • y) = Real.toNNReal (Real.exp (-(finrank ℝ F * a w p))) • μ₀ := fun w p => by
    rw [Measure.map_addHaar_smul _ (Real.exp_pos _).ne', ← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]
    rfl
  have n0 : ∀ x : ℝ, Real.toNNReal (Real.exp x) ≠ 0 := fun x => (Real.toNNReal_pos.2 (Real.exp_pos x)).ne'
  have h2 : ∀ w, (Measure.pi fun _ : κ => μ₀).map (fun (y : κ → F) p => Real.exp (a w p) • y p) =
      (∏ p, Real.toNNReal (Real.exp (-(finrank ℝ F * a w p)))) • Measure.pi fun _ : κ => μ₀ := fun w =>
    map_pi _ _ (m1 w) _ (fun p => n0 _) (h1 w)
  have := map_pi (fun _ : ι => Measure.pi fun _ : κ => μ₀) _ (fun w => CompatibilityTheory.measurable_pi_lambda _ fun p => (m1 w p).comp (measurable_pi_apply p)) _
    (fun w => Finset.prod_ne_zero_iff.2 fun p _ => n0 _) h2
  refine this.trans ?_
  have e : (∏ w, ∏ p, Real.toNNReal (Real.exp (-(finrank ℝ F * a w p)))) = Real.toNNReal (Real.exp (-(finrank ℝ F * ∑ w, ∑ p, a w p))) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_prod, Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [← Real.exp_sum]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [e]; rfl
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def sc (τ : E K n) (Y : ArchimedeanUnipotentCoordinates K n) : ArchimedeanUnipotentCoordinates K n :=
  (fun w p => Real.exp (τ.1 w p.1.1 - τ.1 w p.1.2) • Y.1 w p, fun w p => Real.exp (τ.2 w p.1.1 - τ.2 w p.1.2) • Y.2 w p)
def lam (τ : E K n) : ℝ := (∑ w, ∑ p : AboveDiagonalIndex₃ n, (τ.1 w p.1.1 - τ.1 w p.1.2)) + 2 * ∑ w, ∑ p : AboveDiagonalIndex₃ n, (τ.2 w p.1.1 - τ.2 w p.1.2)
theorem sc_vol (τ : E K n) : Measure.map (sc τ) (volume : Measure (ArchimedeanUnipotentCoordinates K n)) = ENNReal.ofReal (Real.exp (-lam τ)) • volume := by
  have a1 := sc_pi (volume : Measure ℝ) (fun (w : RP K) (p : AboveDiagonalIndex₃ n) => τ.1 w p.1.1 - τ.1 w p.1.2)
  have a2 := sc_pi (volume : Measure ℂ) (fun (w : CP K) (p : AboveDiagonalIndex₃ n) => τ.2 w p.1.1 - τ.2 w p.1.2)
  have m1 : Measurable fun (Y : RP K → AboveDiagonalIndex₃ n → ℝ) w p => Real.exp (τ.1 w p.1.1 - τ.1 w p.1.2) • Y w p := by fun_prop
  have m2 : Measurable fun (Y : CP K → AboveDiagonalIndex₃ n → ℂ) w p => Real.exp (τ.2 w p.1.1 - τ.2 w p.1.2) • Y w p := by fun_prop
  rw [Measure.volume_eq_prod]
  have := Measure.map_prod_map (volume : Measure (RP K → AboveDiagonalIndex₃ n → ℝ)) (volume : Measure (CP K → AboveDiagonalIndex₃ n → ℂ)) m1 m2
  refine this.symm.trans ?_
  simp only [volume_pi] at a1 a2 ⊢
  rw [a1, a2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, lam, Complex.finrank_real_complex]
  simp only [finrank_self]
  congr 2
  push_cast; ring
theorem tt_conj (τ : E K n) (Y : ArchimedeanUnipotentCoordinates K n) : tt τ * unipotentOfCoordinates₃ Y * (tt τ)⁻¹ = unipotentOfCoordinates₃ (sc τ Y) :=
  Prod.ext (funext fun w => by
      show dd (τ.1 w) * uG (Y.1 w) * (dd (τ.1 w))⁻¹ = uG _
      rw [expDiagonal_conj_unipotent]; rfl)
    (funext fun w => by
      show dd (τ.2 w) * uG (Y.2 w) * (dd (τ.2 w))⁻¹ = uG _
      rw [expDiagonal_conj_unipotent]; congr 1)
theorem lint_conj (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure] (τ : E K n) {φ : ArchimedeanGL₃ K n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ (tt τ * u.1 * (tt τ)⁻¹) ∂l = ENNReal.ofReal (Real.exp (-lam τ)) * ∫⁻ u, φ u.1 ∂l := by
  obtain ⟨c, c0, rfl⟩ := haar_eq l
  have mu : Measurable (unipotentOfCoordinates₃ : ArchimedeanUnipotentCoordinates K n → ArchimedeanGL₃ K n) := (continuous_subtype_val.comp (eY (K := K) (m := n)).continuous).measurable
  have ms : Measurable (sc τ : ArchimedeanUnipotentCoordinates K n → ArchimedeanUnipotentCoordinates K n) := by
    unfold sc; fun_prop
  simp only [lintegral_smul_measure, lintegral_unipotentCoordinateMeasure, ArchimedeanWhittakerTheory.Jac.eY_val_eq_uY, tt_conj]
  rw [show (∫⁻ Y, φ (unipotentOfCoordinates₃ (sc τ Y))) = ∫⁻ Z, φ (unipotentOfCoordinates₃ Z) ∂Measure.map (sc τ) volume from (lintegral_map (hφ.comp mu) ms).symm, sc_vol,
    lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul]; ring
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂)
open RankinSelbergTheory.HeightIntegrability (pw measurable_pw pw_mul_pw_le_pw_mul)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance : MeasurableMul (ArchUnipotent K n) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
theorem exB {ν μ : Measure (ArchimedeanGL₃ K n)} {l : Measure (ArchUnipotent K n)} [hμ : μ.IsHaarMeasure] [hl : l.IsHaarMeasure]
    (hint : ∀ f : ArchimedeanGL₃ K n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν) :
    ∃ β : ArchimedeanGL₃ K n → ℝ≥0∞, Measurable β ∧ (∀ g, β g ≠ 0) ∧ (∀ g, ∀ k ∈ ArchimedeanMaximalCompact₂ K n, β (g * k) = β g) ∧ ∀ x, ∫⁻ u, β (u.1 * x) ∂l < ∞ := by
  obtain ⟨R, hR⟩ := ArchimedeanWhittakerTheory.Ker.htInt K n μ hμ
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant l
  have mpw := measurable_pw (K := K) (m := n) R
  set P : ArchimedeanGL₃ K n → ℝ≥0∞ := fun x => ∫⁻ u, pw R (u.1 * x) ∂l with hP
  have mP : Measurable P :=
    Measurable.lintegral_prod_right' (f := fun p : ArchimedeanGL₃ K n × ArchUnipotent K n => pw R (p.2.1 * p.1)) (mpw.comp (by fun_prop))
  have fin : ∫⁻ x, P x ∂ν < ∞ := by
    rw [hP, ← hint _ mpw]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hR.2
  have ν0 : ν ≠ 0 := fun e => by
    have := hint (fun _ => 1) measurable_const
    rw [e] at this
    simp at this
    have q := isOpen_univ.measure_pos μ univ_nonempty
    rw [this] at q; simp at q
  obtain ⟨x₀, hx₀⟩ : ∃ x, P x < ∞ := by
    have a := ae_lt_top mP fin.ne
    by_contra h
    push Not at h
    have : ∀ᵐ x ∂ν, False := a.mono fun x hx => (h x).not_gt hx
    exact ν0 (by simpa using this)
  have pw0 : ∀ g : ArchimedeanGL₃ K n, pw R g ≠ 0 := fun g => by
    have := ArchimedeanWhittakerTheory.Ker.ht_pos g
    simp only [RankinSelbergTheory.HeightIntegrability.pw, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have Pfin : ∀ x, P x < ∞ := fun x => by
    have a : P x * pw R (x⁻¹ * x₀) ≤ P x₀ := by
      rw [hP, ← lintegral_mul_const' _ _ (by simp [RankinSelbergTheory.HeightIntegrability.pw])]
      refine lintegral_mono fun v => ?_
      have := pw_mul_pw_le_pw_mul R (v.1 * x) (x⁻¹ * x₀)
      simpa [mul_assoc] using this
    have b : P x * pw R (x⁻¹ * x₀) < ∞ := a.trans_lt hx₀
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_mul (pw0 _)] at b
    exact lt_irrefl _ b
  have hb0 := fun g : ArchimedeanGL₃ K n => hB_pos g
  refine ⟨fun g => ENNReal.ofReal (hB g ^ R)⁻¹, ((continuous_hB.pow R).inv₀ fun x => (pow_pos (hb0 x) _).ne').measurable.ennreal_ofReal,
    fun g => ?_, fun g k hk => by simp only [hB_mul_of_mem_Kc g hk], fun x => ?_⟩
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; have := hb0 g; positivity
  · have c1 : (0 : ℝ) < 1 + 2 * n := by positivity
    have le : ∀ g : ArchimedeanGL₃ K n, ENNReal.ofReal (hB g ^ R)⁻¹ ≤ ENNReal.ofReal ((1 + 2 * n) ^ R) * pw R g := fun g => by
      rw [RankinSelbergTheory.HeightIntegrability.pw, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 := ArchimedeanWhittakerTheory.Ker.ht_pos g
      have h1 := hb0 g
      rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ h0.le ((height_le_mul_hB g).trans (by rw [mul_comm])) R
    refine (lintegral_mono fun u => le _).trans_lt ?_
    have m2 : Measurable fun u : ArchUnipotent K n => pw R (u.1 * x) := mpw.comp (continuous_subtype_val.mul continuous_const).measurable
    rw [lintegral_const_mul _ m2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Pfin x)
theorem quasi {ν μ : Measure (ArchimedeanGL₃ K n)} {l : Measure (ArchUnipotent K n)} [hμ : μ.IsHaarMeasure] [hl : l.IsHaarMeasure]
    (hint : ∀ f : ArchimedeanGL₃ K n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν) :
    ∃ B : E K n → ℝ≥0∞, Measurable B ∧ (∀ y, B y ≠ 0 ∧ B y ≠ ∞) ∧ ∀ (f : E K n → ℝ≥0∞) (τ : E K n), Measurable f →
      ∫⁻ x, f (lg x) * B (lg x) ∂ν = ∫⁻ x, f (τ + lg x) * (ENNReal.ofReal (Real.exp (-lam τ)) * B (τ + lg x)) ∂ν := by
  obtain ⟨β, mβ, β0, βK, βf⟩ := exB hint
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant l
  have mlg : Measurable (lg : ArchimedeanGL₃ K n → E K n) := continuous_logIwasawa.measurable
  set Bt : ArchimedeanGL₃ K n → ℝ≥0∞ := fun x => ∫⁻ u, β (u.1 * x) ∂l with hBt
  have mBt : Measurable Bt :=
    Measurable.lintegral_prod_right' (f := fun p : ArchimedeanGL₃ K n × ArchUnipotent K n => β (p.2.1 * p.1)) (mβ.comp (by fun_prop))
  have mu : ∀ x, Measurable fun u : ArchUnipotent K n => β (u.1 * x) := fun x => mβ.comp (continuous_subtype_val.mul continuous_const).measurable
  have hN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, Bt (u * x) = Bt x := fun u hu x => by
    have := lintegral_mul_right_eq_self (μ := l) (fun v : ArchUnipotent K n => β (v.1 * x)) (⟨u, L1.mem_archimedeanUnipotent_iff.2 hu⟩ : ArchUnipotent K n)
    simpa [hBt, mul_assoc] using this
  have hK : ∀ x, ∀ k ∈ ArchimedeanMaximalCompact₂ K n, Bt (x * k) = Bt x := fun x k hk => by
    simp only [hBt, ← mul_assoc, βK _ k hk]
  have hd : ∀ x, Bt x = Bt (tt (lg x)) := fun x => by
    obtain ⟨u, k, hu, hk, e⟩ := exists_archimedean_iwasawa x
    conv_lhs => rw [e]
    rw [hK _ k hk, hN u hu]
  have mtt : Measurable (tt : E K n → ArchimedeanGL₃ K n) := tt_cont.measurable
  refine ⟨fun y => Bt (tt y), mBt.comp mtt, fun y => ⟨fun h => ?_, (βf _).ne⟩, fun f τ mf => ?_⟩
  · have := (lintegral_pos_iff_support (mu (tt y))).2 (by
      have e : Function.support (fun u : ArchUnipotent K n => β (u.1 * tt y)) = univ := Set.eq_univ_of_forall fun u => β0 _
      rw [e]; exact isOpen_univ.measure_pos l univ_nonempty)
    exact this.ne' h
  have s1 : ∫⁻ g, f (lg g) * β g ∂μ = ∫⁻ x, f (lg x) * Bt (tt (lg x)) ∂ν := by
    rw [hint (fun g => f (lg g) * β g) ((mf.comp mlg).mul mβ)]
    refine lintegral_congr fun x => ?_
    have e : ∀ u : ArchUnipotent K n, f (lg (u.1 * x)) * β (u.1 * x) = f (lg x) * β (u.1 * x) := fun u => by
      rw [logIwasawa_unipotent_mul (L1.mem_archimedeanUnipotent_iff.1 u.2)]
    simp only [e]
    rw [lintegral_const_mul _ (mu x), ← hd]
  have s2 : ∫⁻ g, f (lg g) * β g ∂μ = ∫⁻ g, f (τ + lg g) * β (tt τ * g) ∂μ := by
    have := lintegral_mul_left_eq_self (μ := μ) (fun g => f (lg g) * β g) (tt τ)
    simp only [lg_tt_mul_eq_add] at this
    exact this.symm
  have mL : Measurable fun g : ArchimedeanGL₃ K n => tt τ * g := (continuous_const_mul _).measurable
  rw [← s1, s2, hint (fun g => f (τ + lg g) * β (tt τ * g)) ((mf.comp (mlg.const_add τ)).mul (mβ.comp mL))]
  refine lintegral_congr fun x => ?_
  have e : ∀ u : ArchUnipotent K n, f (τ + lg (u.1 * x)) * β (tt τ * (u.1 * x)) = f (τ + lg x) * β (tt τ * (u.1 * x)) := fun u => by
    rw [logIwasawa_unipotent_mul (L1.mem_archimedeanUnipotent_iff.1 u.2)]
  have e2 : ∀ u : ArchUnipotent K n, β (tt τ * (u.1 * x)) = (fun v => β (v * (tt τ * x))) (tt τ * u.1 * (tt τ)⁻¹) := fun u => by
    simp only [mul_assoc, inv_mul_cancel_left]
  have mv : Measurable fun v : ArchimedeanGL₃ K n => β (v * (tt τ * x)) := mβ.comp (continuous_mul_const _).measurable
  simp only [e]
  have m3 : Measurable fun u : ArchUnipotent K n => β (tt τ * (u.1 * x)) :=
    mβ.comp (mL.comp (continuous_subtype_val.mul continuous_const).measurable)
  rw [lintegral_const_mul _ m3]
  simp only [e2]
  rw [lint_conj l τ mv, ← lg_tt_mul_eq_add, ← hd]
instance volE : (volume : Measure (E K n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
instance borelSpace_E : BorelSpace (E K n) := Prod.borelSpace
theorem lam_add (a b : E K n) : lam (a + b) = lam a + lam b := by
  simp only [lam, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]; ring
theorem lam_cont : Continuous (lam : E K n → ℝ) := by
  unfold lam
  fun_prop
theorem key {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) : ∃ c : ℝ≥0, ∀ f : E K n → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (lg x) ∂ν = c * ∫⁻ y, f y * ENNReal.ofReal (Real.exp (-lam y)) := by
  obtain ⟨sf, μ, l, hμ, hl, hint⟩ := id hν
  obtain ⟨B, mB, Bne, hB⟩ := quasi hint
  have mlg : Measurable (lg : ArchimedeanGL₃ K n → E K n) := continuous_logIwasawa.measurable
  set m : Measure (E K n) := ν.map lg with hm
  set ρ : E K n → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (lam y)) with hρ
  have mρ : Measurable ρ := (Real.continuous_exp.comp lam_cont).measurable.ennreal_ofReal
  have mm : ∀ g : E K n → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂m = ∫⁻ x, g (lg x) ∂ν := fun g mg => lintegral_map mg mlg
  have q : ∀ (g : E K n → ℝ≥0∞) (τ : E K n), Measurable g →
      ∫⁻ y, g y ∂m = ENNReal.ofReal (Real.exp (-lam τ)) * ∫⁻ y, g (τ + y) ∂m := fun g τ mg => by
    have mτ : Measurable fun y : E K n => τ + y := measurable_const_add τ
    have m2 : Measurable fun x => g (τ + lg x) := mg.comp (mτ.comp mlg)
    rw [mm g mg, mm (fun y => g (τ + y)) (mg.comp mτ), ← lintegral_const_mul _ m2]
    have := hB (fun y => g y / B y) τ (mg.div mB)
    have c : ∀ y, g y / B y * B y = g y := fun y => ENNReal.div_mul_cancel (Bne y).1 (Bne y).2
    simp only [c] at this
    rw [this]
    refine lintegral_congr fun x => ?_
    rw [mul_left_comm, c]
  set ν' : Measure (E K n) := m.withDensity ρ with hν'
  have li : ∀ g : E K n → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂ν' = ∫⁻ y, ρ y * g y ∂m := fun g mg => by
    rw [hν', lintegral_withDensity_eq_lintegral_mul _ mρ mg]; rfl
  have inv : ∀ (g : E K n → ℝ≥0∞) (τ : E K n), Measurable g → ∫⁻ y, g (τ + y) ∂ν' = ∫⁻ y, g y ∂ν' := fun g τ mg => by
    have mτ : Measurable fun y : E K n => τ + y := measurable_const_add τ
    have m2 : Measurable fun y => ρ (τ + y) * g (τ + y) := (mρ.comp mτ).mul (mg.comp mτ)
    rw [li g mg, li (fun y => g (τ + y)) (mg.comp mτ), q (fun y => ρ y * g y) τ (mρ.mul mg), ← lintegral_const_mul _ m2]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, hρ]
    simp only []
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, lam_add, neg_add_cancel_left]
  have : ν'.IsAddLeftInvariant := ⟨fun τ => by
    refine Measure.ext fun A hA => ?_
    have mτ : Measurable fun y : E K n => τ + y := measurable_const_add τ
    have e : ((fun y : E K n => τ + y) ⁻¹' A).indicator (1 : E K n → ℝ≥0∞) = fun y => A.indicator 1 (τ + y) := by
      ext y; simp only [Set.indicator, Set.mem_preimage]; rfl
    rw [Measure.map_apply mτ hA, ← lintegral_indicator_one hA, ← lintegral_indicator_one (mτ hA), e]
    exact inv _ τ (measurable_one.indicator hA)⟩
  have : IsFiniteMeasureOnCompacts ν' := ⟨fun C hC => by
    obtain ⟨M, hM⟩ := hC.bddAbove_image lam_cont.continuousOn
    have hC' : IsCompact ((fun p : E K n × ArchimedeanGL₃ K n => tt p.1 * p.2) '' (C ×ˢ ArchimedeanMaximalCompact₂ K n)) :=
      (hC.prod RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact).image ((tt_cont.comp continuous_fst).mul continuous_snd)
    have fin := ((RankinSelbergTheory.L1.sec K n).2 ν hν).1 _ hC'
    have sub : lg ⁻¹' C ⊆ {g | ∃ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ (fun p : E K n × ArchimedeanGL₃ K n => tt p.1 * p.2) '' (C ×ˢ ArchimedeanMaximalCompact₂ K n), g = u * ρ} := fun g hg => by
      obtain ⟨u, k, hu, hk, e⟩ := exists_archimedean_iwasawa g
      exact ⟨u, hu, _, ⟨(lg g, k), ⟨hg, hk⟩, rfl⟩, by rw [mul_assoc] at e; exact e⟩
    have mC : m C < ∞ := by
      rw [hm, Measure.map_apply mlg hC.measurableSet]
      exact (measure_mono sub).trans_lt fin
    rw [hν', withDensity_apply _ hC.measurableSet]
    calc ∫⁻ y in C, ρ y ∂m ≤ ∫⁻ y in C, ENNReal.ofReal (Real.exp M) ∂m := setLIntegral_mono' hC.measurableSet fun y hy =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hM ⟨y, hy, rfl⟩))
      _ < ∞ := by
        rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top mC⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ν' = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ν' volume⟩
  refine ⟨c, fun f mf => ?_⟩
  have md : Measurable fun y : E K n => ENNReal.ofReal (Real.exp (-lam y)) :=
    (Real.continuous_exp.comp lam_cont.neg).measurable.ennreal_ofReal
  have := li (fun y => f y * ENNReal.ofReal (Real.exp (-lam y))) (mf.mul md)
  rw [hc, lintegral_smul_measure] at this
  rw [← mm f mf, ENNReal.smul_def, smul_eq_mul] at *
  rw [this]
  refine lintegral_congr fun y => ?_
  rw [mul_left_comm, hρ]
  simp only []
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel]; simp
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.Lr (dI)
open ArchimedeanWhittakerTheory.Jac (AboveDiagonalIndex₃)
open ArchimedeanWhittakerTheory.R (phI simpleRootProduct)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
abbrev ArchimedeanCoordinateIndex₂ (K : Type) [Field K] [NumberField K] (n : ℕ) := (RP K × Fin n) ⊕ (CP K × Fin n)
def fl (y : E K n) : ArchimedeanCoordinateIndex₂ K n → ℝ := Sum.elim (fun p => y.1 p.1 p.2) (fun p => y.2 p.1 p.2)
def pr (a y : E K n) : ℝ := ∑ p, fl a p * fl y p
theorem pairing_eq_sum_add_sum (a y : E K n) : pr a y = (∑ w, ∑ i, a.1 w i * y.1 w i) + ∑ w, ∑ i, a.2 w i * y.2 w i := by
  simp [pr, fl, Fintype.sum_sum_type, Fintype.sum_prod_type]
theorem dI1 (g : ArchimedeanGL₃ K n) (w i) : dI (g.1 w) i = Real.exp ((lg g).1 w i) := (Real.exp_log (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _)).symm
theorem dI2 (g : ArchimedeanGL₃ K n) (w i) : dI (g.2 w) i = Real.exp ((lg g).2 w i) := (Real.exp_log (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _)).symm
def cf (c : ArchimedeanWhittakerTheory.Par K m) : E K m :=
  (fun w a => (c.1 w a.rev).re + ((m : ℝ) - 1) / 2 - a, fun w a => 2 * ((c.2 w a.rev).re + ((m : ℝ) - 1) / 2 - a))
theorem rho_re (a : Fin m) : (rhoB m a).re = ((m : ℝ) - 1) / 2 - a := by
  simp [rhoB]
theorem ph1 (ν : Fin m → ℝ) (g : GL (Fin m) ℝ) : LocalHarmonicAnalysis.Lr.ph ν g = Real.exp (∑ a, (ν a + ((m : ℝ) - 1) / 2 - a) * Real.log (dI g a)) := by
  rw [LocalHarmonicAnalysis.Lr.ph, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Real.rpow_def_of_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _), rho_re, mul_comm (Real.log _)]
  congr 2
  simp [LocalHarmonicAnalysis.Lr.dk]; ring
theorem ph2 (ν : Fin m → ℝ) (g : GL (Fin m) ℂ) : LocalHarmonicAnalysis.Lr.ph ν g = Real.exp (∑ a, 2 * (ν a + ((m : ℝ) - 1) / 2 - a) * Real.log (dI g a)) := by
  rw [LocalHarmonicAnalysis.Lr.ph, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Real.rpow_def_of_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _), rho_re, mul_comm (Real.log _)]
  congr 2
  simp [LocalHarmonicAnalysis.Lr.dk]; ring
theorem gauge_eq_exp_pairing_logIwasawa (c : ArchimedeanWhittakerTheory.Par K m) (g : ArchimedeanGL₃ K m) : phI c g = Real.exp (pr (cf c) (lg g)) := by
  rw [phI, pairing_eq_sum_add_sum, Real.exp_add]
  congr 1
  · rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ph1]; rfl
  · rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ph2]; rfl
def rr (y : E K m) : ℝ := ∏ i : Fin m, ∏ j : Fin m, if j.val = i.val + 1 then
  (∏ w, (1 + Real.exp (y.1 w i - y.1 w j))) * ∏ w, (1 + Real.exp (y.2 w i - y.2 w j)) else 1
theorem rootGauge_eq_rootProduct_logIwasawa (g : ArchimedeanGL₃ K m) : simpleRootProduct g = rr (lg g) := by
  unfold simpleRootProduct rr
  simp only [dI1 g, dI2 g, Real.exp_sub]
def dE : E K n := (fun _ _ => 1, fun _ _ => 2)
theorem absDet_eq_exp_pairing_logIwasawa (g : ArchimedeanGL₃ K n) : adI g = Real.exp (pr dE (lg g)) := by
  have e : adI g = (∏ w, ‖(g.1 w).val.det‖) * ∏ w, ‖(g.2 w).val.det‖ ^ 2 := by
    simp [adI, ad, abI, adelicDet]
  rw [e, pairing_eq_sum_add_sum, Real.exp_add]
  congr 1
  · rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← ArchimedeanWhittakerTheory.Jac.minorBound_zero_eq_norm_det, LocalHarmonicAnalysis.Lr.RowExteriorNorm, Real.exp_sum]
    simp [dE, dI1 g]
  · rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have e2 : (∏ a : Fin n with 0 ≤ a.val, dI (g.2 w) a) = Real.exp (∑ i, (lg g).2 w i) := by
      simp [dI2 g, Real.exp_sum]
    have e3 : Real.exp (∑ i, (lg g).2 w i) ^ 2 = Real.exp (∑ i, (dE : E K n).2 w i * (lg g).2 w i) := by
      rw [← Real.exp_nat_mul]; congr 1; simp [dE, Finset.mul_sum]
    rw [← ArchimedeanWhittakerTheory.Jac.minorBound_zero_eq_norm_det, LocalHarmonicAnalysis.Lr.RowExteriorNorm, e2, e3]
theorem sum_positive_roots_eq (t : Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, (t p.1.1 - t p.1.2) = ∑ i : Fin n, ((n : ℝ) - 1 - 2 * i) * t i := by
  have e : ∑ a ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (t a.1 - t a.2) = ∑ p : AboveDiagonalIndex₃ n, (t p.1.1 - t p.1.2) :=
    Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) _ (fun x => by simp) (fun p : Fin n × Fin n => t p.1 - t p.2)
  have e1 : ∀ i : Fin n, ∑ j : Fin n, (if i < j then t i else 0) = ((n : ℝ) - 1 - i) * t i := fun i => by
    have f : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext; simp
    have := i.2
    rw [← Finset.sum_filter, f, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  have e2 : ∀ j : Fin n, ∑ i : Fin n, (if i < j then t j else 0) = (j : ℝ) * t j := fun j => by
    have f : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
    rw [← Finset.sum_filter, f, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have e3 : ∀ i j : Fin n, (if i < j then t i - t j else 0) = (if i < j then t i else 0) - if i < j then t j else 0 := fun i j => by
    split_ifs <;> simp
  rw [← e, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [e3, Finset.sum_sub_distrib, e1]
  rw [Finset.sum_comm (f := fun i j => if i < j then t j else 0)]
  simp only [e2]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
def mE : E K n := (fun _ i => (n : ℝ) - 1 - 2 * i, fun _ i => 2 * ((n : ℝ) - 1 - 2 * i))
theorem lam_eq (y : E K n) : lam y = pr mE y := by
  simp only [lam, sum_positive_roots_eq, pairing_eq_sum_add_sum, mE, Finset.mul_sum, mul_assoc]
def ee (y : E K n) : E K (n + 1) := (fun w => Fin.snoc (α := fun _ => ℝ) (y.1 w) 0, fun w => Fin.snoc (α := fun _ => ℝ) (y.2 w) 0)
def tc (a : E K (n + 1)) : E K n := (fun w i => a.1 w i.castSucc, fun w i => a.2 w i.castSucc)
theorem lg_emI_eq_ee_lg (h : ArchimedeanGL₃ K n) : lg (archimedeanEmbedding n.le_succ h) = ee (lg h) := by
  refine Prod.ext (funext fun w => funext fun i => ?_) (funext fun w => funext fun i => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · show Real.log (dI ((archimedeanEmbedding n.le_succ h).1 w) _) = Fin.snoc (α := fun _ => ℝ) _ _ _
      rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst, (iwasawaDiagonal_embedding _).2]; simp
    · show Real.log (dI ((archimedeanEmbedding n.le_succ h).1 w) _) = Fin.snoc (α := fun _ => ℝ) _ _ _
      rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst, (iwasawaDiagonal_embedding _).1]; simp [lg]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · show Real.log (dI ((archimedeanEmbedding n.le_succ h).2 w) _) = Fin.snoc (α := fun _ => ℝ) _ _ _
      rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd, (iwasawaDiagonal_embedding _).2]; simp
    · show Real.log (dI ((archimedeanEmbedding n.le_succ h).2 w) _) = Fin.snoc (α := fun _ => ℝ) _ _ _
      rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd, (iwasawaDiagonal_embedding _).1]; simp [lg]
theorem coordPairing_embedding (a : E K (n + 1)) (y : E K n) : pr a (ee y) = pr (tc a) y := by
  simp [pairing_eq_sum_add_sum, ee, tc, Fin.sum_univ_castSucc]
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Module
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open ArchimedeanWhittakerTheory.R (phI simpleRootProduct)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem exp_sub_last_le_prod (x : Fin (n + 1) → ℝ) (T : Fin n → ℝ) (hT : ∀ i, 1 + Real.exp (x i.castSucc - x i.succ) ≤ T i) (a) :
    Real.exp (x a - x (Fin.last n)) ≤ ∏ i, T i := by
  induction n with
  | zero =>
    obtain rfl : a = Fin.last 0 := Fin.ext (by have := a.2; simp)
    simp
  | succ n ih =>
    have ih' := ih (fun i : Fin (n + 1) => x i.succ) (fun i : Fin n => T i.succ) (fun i : Fin n => by
      have := hT i.succ
      rwa [← Fin.succ_castSucc] at this)
    have T0 := hT 0
    have e0 := Real.exp_pos (x (Fin.castSucc 0) - x (Fin.succ 0))
    have l1 : (1 : ℝ) ≤ ∏ i : Fin n, T i.succ := by
      have := ih' (Fin.last n)
      simpa using this
    rw [Fin.prod_univ_succ, ← Fin.succ_last]
    refine Fin.cases ?_ (fun a => ?_) a
    · have := ih' 0
      rw [show x 0 - x (Fin.last n).succ = (x (Fin.castSucc 0) - x (Fin.succ 0)) + (x (Fin.succ 0) - x (Fin.last n).succ) by
        simp, Real.exp_add]
      exact mul_le_mul (by linarith) this (Real.exp_pos _).le (by linarith)
    · have := ih' a
      calc _ ≤ ∏ i : Fin n, T i.succ := this
        _ ≤ T 0 * ∏ i : Fin n, T i.succ := le_mul_of_one_le_left (by linarith) (by linarith)
theorem rr_eq_prod_one_add_exp_sub (y : E K (n + 1)) : rr y = ∏ i : Fin n, ((∏ w, (1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ))) *
    ∏ w, (1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ))) := by
  rw [rr, Fin.prod_univ_castSucc]
  have l : ∀ j : Fin (n + 1), ¬ (j.val = (Fin.last n).val + 1) := fun j => by simp; omega
  simp only [l, if_false, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single i.succ]
  · simp
  · intro j _ h
    rw [if_neg fun e => h (Fin.ext (by simpa using e))]
  · simp
theorem one_le_prod_e {ι : Type} [Fintype ι] (f : ι → ℝ) : 1 ≤ ∏ w, (1 + Real.exp (f w)) := by
  have : (∏ w : ι, (1 : ℝ)) ≤ ∏ w, (1 + Real.exp (f w)) :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => by have := Real.exp_pos (f w); linarith
  simpa using this
theorem le_prod_e {ι : Type} [Fintype ι] (f : ι → ℝ) (w : ι) : 1 + Real.exp (f w) ≤ ∏ w, (1 + Real.exp (f w)) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have : (∏ w ∈ Finset.univ.erase w, (1 : ℝ)) ≤ ∏ w ∈ Finset.univ.erase w, (1 + Real.exp (f w)) :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => by have := Real.exp_pos (f w); linarith
  have p := Real.exp_pos (f w)
  exact le_mul_of_one_le_right (by linarith) (by simpa using this)
theorem one_le_rootProduct (y : E K (n + 1)) : 1 ≤ rr y := by
  rw [rr_eq_prod_one_add_exp_sub]
  have : (∏ i : Fin n, (1 : ℝ)) ≤ ∏ i : Fin n, ((∏ w, (1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ))) *
      ∏ w, (1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ))) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
    one_le_mul_of_one_le_of_one_le (one_le_prod_e _) (one_le_prod_e (fun w => y.2 w i.castSucc - y.2 w i.succ))
  simpa using this
theorem exp_real_root_le_prod_one_add (y : E K (n + 1)) (w : RP K) (i : Fin n) : 1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ) ≤
    (∏ w, (1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ))) * ∏ w, (1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ)) :=
  (le_prod_e (fun w => y.1 w i.castSucc - y.1 w i.succ) w).trans
    (le_mul_of_one_le_right (by linarith [one_le_prod_e fun w => y.1 w i.castSucc - y.1 w i.succ]) (one_le_prod_e _))
theorem exp_complex_root_le_prod_one_add (y : E K (n + 1)) (w : CP K) (i : Fin n) : 1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ) ≤
    (∏ w, (1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ))) * ∏ w, (1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ)) :=
  (le_prod_e (fun w => y.2 w i.castSucc - y.2 w i.succ) w).trans
    (le_mul_of_one_le_left (by linarith [one_le_prod_e fun w => y.2 w i.castSucc - y.2 w i.succ]) (one_le_prod_e _))
theorem coord_le (y : E K n) (p : ArchimedeanCoordinateIndex₂ K n) : Real.exp (fl y p) ≤ rr (ee y) := by
  rw [rr_eq_prod_one_add_exp_sub]
  rcases p with ⟨w, i⟩ | ⟨w, i⟩
  · have := exp_sub_last_le_prod ((ee y).1 w) _ (fun i => exp_real_root_le_prod_one_add (ee y) w i) i.castSucc
    simpa [ee, fl] using this
  · have := exp_sub_last_le_prod ((ee y).2 w) _ (fun i => exp_complex_root_le_prod_one_add (ee y) w i) i.castSucc
    simpa [ee, fl] using this
theorem bd_core {I : Type} [Fintype I] (A z : I → ℝ) {ε₀ : ℝ} (h0 : 0 < ε₀) (hA : ∀ p, ε₀ ≤ A p) (N : ℕ) (hN : ∑ p, A p + 1 ≤ N)
    {R : ℝ} (hR : 1 ≤ R) (hz : ∀ p, Real.exp (z p) ≤ R) :
    Real.exp (∑ p, A p * z p) / R ^ N ≤ 1 ∧ ∀ p, Real.exp (∑ p, A p * z p) / R ^ N ≤ Real.exp (-(min 1 ε₀ * |z p|)) := by
  have R0 : 0 < R := by linarith
  set S := Real.log R with hS
  have S0 : 0 ≤ S := Real.log_nonneg hR
  have zS : ∀ p, z p ≤ S := fun p => (Real.le_log_iff_exp_le R0).2 (hz p)
  have e : Real.exp (∑ p, A p * z p) / R ^ N = Real.exp (∑ p, A p * z p - N * S) := by
    rw [Real.exp_sub, Real.exp_nat_mul, hS, Real.exp_log R0]
  have A0 : ∀ p, 0 ≤ A p := fun p => h0.le.trans (hA p)
  have sm : ∑ p, A p * z p = (∑ p, A p) * S - ∑ p, A p * (S - z p) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
  have nn : ∀ p, 0 ≤ A p * (S - z p) := fun p => mul_nonneg (A0 p) (by linarith [zS p])
  have tot : 0 ≤ ∑ p, A p * (S - z p) := Finset.sum_nonneg fun p _ => nn p
  have hNS : (∑ p, A p + 1) * S ≤ N * S := mul_le_mul_of_nonneg_right hN S0
  rw [e]
  refine ⟨?_, fun p => Real.exp_le_exp.2 ?_⟩
  · rw [← Real.exp_zero]; refine Real.exp_le_exp.2 ?_
    rw [sm]; nlinarith
  · have sp : A p * (S - z p) ≤ ∑ p, A p * (S - z p) := Finset.single_le_sum (f := fun p => A p * (S - z p)) (fun p _ => nn p) (Finset.mem_univ p)
    have q : ε₀ * (S - z p) ≤ A p * (S - z p) := mul_le_mul_of_nonneg_right (hA p) (by linarith [zS p])
    have m1 := min_le_left 1 ε₀
    have m2 := min_le_right 1 ε₀
    have m0 : 0 < min 1 ε₀ := lt_min one_pos h0
    have main : ∑ p, A p * z p - N * S ≤ -S - ε₀ * (S - z p) := by rw [sm]; nlinarith
    refine main.trans ?_
    rcases le_total 0 (z p) with c | c
    · rw [abs_of_nonneg c]
      have : min 1 ε₀ * z p ≤ S := by nlinarith [zS p]
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 (zS p))]
    · rw [abs_of_nonpos c]
      nlinarith
theorem norm_E_le {y : E K n} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ p, |fl y p| ≤ t) : ‖y‖ ≤ t := by
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · exact (pi_norm_le_iff_of_nonneg h0).2 fun w => (pi_norm_le_iff_of_nonneg h0).2 fun i => h (.inl (w, i))
  · exact (pi_norm_le_iff_of_nonneg h0).2 fun w => (pi_norm_le_iff_of_nonneg h0).2 fun i => h (.inr (w, i))
theorem decay (A : E K n) {ε₀ : ℝ} (h0 : 0 < ε₀) (hA : ∀ p, ε₀ ≤ fl A p) (N : ℕ) (hN : ∑ p, fl A p + 1 ≤ N) (y : E K n) :
    Real.exp (pr A y) / rr (ee y) ^ N ≤ Real.exp (-(min 1 ε₀ * ‖y‖)) := by
  have R1 := one_le_rootProduct (ee y)
  obtain ⟨b1, b2⟩ := bd_core (fl A) (fl y) h0 hA N hN R1 (coord_le y)
  rw [← pr] at b1 b2
  set V := Real.exp (pr A y) / rr (ee y) ^ N with hV
  have V0 : 0 < V := div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  have m0 : 0 < min 1 ε₀ := lt_min one_pos h0
  have t0 : 0 ≤ -Real.log V / min 1 ε₀ := div_nonneg (by linarith [Real.log_nonpos V0.le b1]) m0.le
  have : ‖y‖ ≤ -Real.log V / min 1 ε₀ := norm_E_le t0 fun p => by
    rw [le_div_iff₀ m0, mul_comm]
    have := (Real.log_le_iff_le_exp V0).2 (b2 p)
    linarith
  have := (le_div_iff₀ m0).1 this
  calc V = Real.exp (Real.log V) := (Real.exp_log V0).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)
theorem exp_le_pow {ε : ℝ} (h : 0 < ε) {r : ℕ} (r0 : 0 < r) {t : ℝ} (t0 : 0 ≤ t) :
    Real.exp (-(ε * t)) ≤ max 1 (r / ε) ^ r * (1 + t) ^ (-(r : ℝ)) := by
  set M := max 1 ((r : ℝ) / ε) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  have M2 : (r : ℝ) / ε ≤ M := le_max_right _ _
  have rp : (0 : ℝ) < r := by exact_mod_cast r0
  have a := Real.add_one_le_exp (ε * t / r)
  have q0 : 0 ≤ ε * t / r := by positivity
  have b : t ≤ M * (ε * t / r) := by
    calc t = (r / ε) * (ε * t / r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right M2 q0
  have c : 1 + t ≤ M * Real.exp (ε * t / r) := by nlinarith
  have d : (1 + t) ^ r ≤ M ^ r * Real.exp (ε * t) := by
    have := pow_le_pow_left₀ (by linarith) c r
    rwa [mul_pow, ← Real.exp_nat_mul, show (r : ℝ) * (ε * t / r) = ε * t by field_simp] at this
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg]
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (M ^ r) (Real.exp (ε * t))]
theorem int_exp {ε : ℝ} (h : 0 < ε) : ∫⁻ y : E K n, ENNReal.ofReal (Real.exp (-(ε * ‖y‖))) < ∞ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = finrank ℝ (E K n) + 1 := ⟨_, rfl⟩
  have r0 : 0 < r := by omega
  have hi := integrable_one_add_norm (E := E K n) (μ := volume) (r := (r : ℝ)) (by rw [hr]; push_cast; linarith)
  have : Integrable (fun y : E K n => Real.exp (-(ε * ‖y‖))) volume :=
    (hi.const_mul (max 1 (r / ε) ^ r)).mono' (Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_le_pow h r0 (norm_nonneg y))
  exact this.lintegral_lt_top
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Module
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open ArchimedeanWhittakerTheory.R (phI simpleRootProduct Str)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem continuous_archimedeanCoordinate (p : ArchimedeanCoordinateIndex₂ K n) : Continuous fun y : E K n => fl y p := by
  rcases p with ⟨w, i⟩ | ⟨w, i⟩ <;> simp only [fl, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
theorem continuous_coordPairing (a : E K n) : Continuous (pr a) := by
  unfold pr
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_archimedeanCoordinate p)
theorem continuous_rootProduct : Continuous (rr : E K m → ℝ) := by
  unfold rr
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const
theorem continuous_coordEmbedding : Continuous (ee : E K n → E K (n + 1)) := by
  refine (continuous_pi fun w => continuous_pi fun i => ?_).prodMk (continuous_pi fun w => continuous_pi fun i => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ee, Fin.snoc_last]; exact continuous_const
    · simp only [ee, Fin.snoc_castSucc]; fun_prop
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ee, Fin.snoc_last]; exact continuous_const
    · simp only [ee, Fin.snoc_castSucc]; fun_prop
theorem coordPairing_linear_combination {A a b d e : E K n} {t : ℝ} (h : ∀ p, fl A p = fl a p + fl b p + t * fl d p - fl e p) (y : E K n) :
    pr A y = pr a y + pr b y + t * pr d y - pr e y := by
  simp only [pr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [h]; ring
def aE (c : ArchimedeanWhittakerTheory.Par K (n + 1)) (c' : ArchimedeanWhittakerTheory.Par K n) (σ : ℝ) : E K n :=
  (fun w i => σ + (c.1 w i.castSucc.rev).re + (c'.1 w i.rev).re, fun w i => 2 * (σ + (c.2 w i.castSucc.rev).re + (c'.2 w i.rev).re))
theorem pr_aE_eq_sum (c : ArchimedeanWhittakerTheory.Par K (n + 1)) (c' : ArchimedeanWhittakerTheory.Par K n) (σ : ℝ) (y : E K n) :
    pr (aE c c' σ) y = pr (cf c) (ee y) + pr (cf c') y + (σ - 1 / 2) * pr dE y - pr mE y := by
  rw [coordPairing_embedding]
  refine coordPairing_linear_combination (fun p => ?_) y
  rcases p with ⟨w, i⟩ | ⟨w, i⟩
  · simp only [fl, Sum.elim_inl, aE, tc, cf, dE, mE, Fin.val_castSucc]; push_cast; ring
  · simp only [fl, Sum.elim_inr, aE, tc, cf, dE, mE, Fin.val_castSucc]; push_cast; ring
theorem archimedeanCoordinate_exponent_pos {c : ArchimedeanWhittakerTheory.Par K (n + 1)} {c' : ArchimedeanWhittakerTheory.Par K n} {σ : ℝ} (h : Str 0 ⊤ σ c c') (p : ArchimedeanCoordinateIndex₂ K n) : 0 < fl (aE c c' σ) p := by
  rcases p with ⟨w, i⟩ | ⟨w, i⟩
  · have := ((h i.castSucc.rev i.rev).1 w).1
    have := EReal.coe_pos.1 this
    simp only [Complex.add_re, Complex.ofReal_re] at this
    exact this
  · have := ((h i.castSucc.rev i.rev).2 w).1
    have := EReal.coe_pos.1 this
    simp only [Complex.add_re, Complex.ofReal_re] at this
    simp only [fl, Sum.elim_inr, aE]
    linarith
theorem ex_min {I : Type} [Finite I] (f : I → ℝ) (h : ∀ p, 0 < f p) : ∃ ε : ℝ, 0 < ε ∧ ∀ p, ε ≤ f p := by
  let g : Option I → ℝ := fun o => match o with
    | none => 1
    | some p => f p
  obtain ⟨o, ho⟩ := Finite.exists_min g
  refine ⟨g o, ?_, fun p => ho (some p)⟩
  rcases o with _ | p
  · exact one_pos
  · exact h p
theorem part1 {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) (c : ArchimedeanWhittakerTheory.Par K (n + 1)) (c' : ArchimedeanWhittakerTheory.Par K n) (σ : ℝ) (h : Str 0 ⊤ σ c c') :
    ∃ N : ℕ, Integrable (fun h => phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N * phI c' h * adI h ^ (σ - 1 / 2)) ν := by
  obtain ⟨ε₀, e0, he⟩ := ex_min _ (archimedeanCoordinate_exponent_pos h)
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ p, fl (aE c c' σ) p + 1)
  refine ⟨N, ?_⟩
  set Ψ : E K n → ℝ := fun y => Real.exp (pr (cf c) (ee y)) / rr (ee y) ^ N * Real.exp (pr (cf c') y) * Real.exp (pr dE y) ^ (σ - 1 / 2) with hΨ
  have R0 : ∀ y : E K n, 0 < rr (ee y) := fun y => zero_lt_one.trans_le (one_le_rootProduct _)
  have Ψ0 : ∀ y, 0 ≤ Ψ y := fun y => by
    have := R0 y
    simp only [hΨ]; positivity
  have hF : ∀ x, phI c (archimedeanEmbedding n.le_succ x) / simpleRootProduct (archimedeanEmbedding n.le_succ x) ^ N * phI c' x * adI x ^ (σ - 1 / 2) = Ψ (lg x) := fun x => by
    rw [gauge_eq_exp_pairing_logIwasawa, gauge_eq_exp_pairing_logIwasawa, rootGauge_eq_rootProduct_logIwasawa, absDet_eq_exp_pairing_logIwasawa, lg_emI_eq_ee_lg]
  have cΨ : Continuous Ψ := by
    refine Continuous.mul (Continuous.mul (Continuous.div (Real.continuous_exp.comp ((continuous_coordPairing _).comp continuous_coordEmbedding))
      ((continuous_rootProduct.comp continuous_coordEmbedding).pow N) fun y => (pow_pos (R0 y) N).ne') (Real.continuous_exp.comp (continuous_coordPairing _)))
      ((Real.continuous_exp.comp (continuous_coordPairing _)).rpow_const fun y => .inl (Real.exp_pos _).ne')
  have mlg : Measurable (lg : ArchimedeanGL₃ K n → E K n) := continuous_logIwasawa.measurable
  simp only [hF]
  refine ⟨(cΨ.measurable.comp mlg).aestronglyMeasurable, ?_⟩
  obtain ⟨c₀, hc⟩ := key hν
  have e1 : ∀ x, ‖Ψ (lg x)‖ₑ = ENNReal.ofReal (Ψ (lg x)) := fun x => by
    rw [← ofReal_norm, Real.norm_of_nonneg (Ψ0 _)]
  have b : ∀ y : E K n, ENNReal.ofReal (Ψ y) * ENNReal.ofReal (Real.exp (-lam y)) ≤ ENNReal.ofReal (Real.exp (-(min 1 ε₀ * ‖y‖))) := fun y => by
    rw [← ENNReal.ofReal_mul (Ψ0 y)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (decay (aE c c' σ) e0 he N hN y))
    rw [pr_aE_eq_sum, lam_eq]
    simp only [hΨ]
    have q : Real.exp (pr dE y) ^ (σ - 1 / 2) = Real.exp ((σ - 1 / 2) * pr dE y) := by rw [← Real.exp_mul, mul_comm]
    rw [q, sub_eq_add_neg _ (pr mE y), Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  show ∫⁻ x, ‖Ψ (lg x)‖ₑ ∂ν < ∞
  simp only [e1]
  rw [hc (fun y => ENNReal.ofReal (Ψ y)) cΨ.measurable.ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono b).trans_lt (int_exp (lt_min one_pos e0)))
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Module
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.Lr (dI)
open ArchimedeanWhittakerTheory (ht)
open ArchimedeanWhittakerTheory.R (phI simpleRootProduct)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂ ent IsDiagonalElement₃)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem le_prod_one {ι : Type} [Fintype ι] (T : ι → ℝ) (h : ∀ i, 1 ≤ T i) (i : ι) : T i ≤ ∏ i, T i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : (∏ w ∈ Finset.univ.erase i, (1 : ℝ)) ≤ ∏ w ∈ Finset.univ.erase i, T w :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => h w
  exact le_mul_of_one_le_right (by linarith [h i]) (by simpa using this)
theorem T_one (y : E K (n + 1)) (i : Fin n) : 1 ≤ (∏ w, (1 + Real.exp (y.1 w i.castSucc - y.1 w i.succ))) *
    ∏ w, (1 + Real.exp (y.2 w i.castSucc - y.2 w i.succ)) :=
  one_le_mul_of_one_le_of_one_le (one_le_prod_e _) (one_le_prod_e (fun w => y.2 w i.castSucc - y.2 w i.succ))
theorem ee_fst_castSucc (y : E K n) (w : RP K) (i : Fin n) : (ee y).1 w i.castSucc = y.1 w i := by simp only [ee, Fin.snoc_castSucc]
theorem ee_snd_castSucc (y : E K n) (w : CP K) (i : Fin n) : (ee y).2 w i.castSucc = y.2 w i := by simp only [ee, Fin.snoc_castSucc]
theorem exp_real_root_le_rootProduct (y : E K n) (w : RP K) (i : ℕ) (l : i + 1 < n) :
    Real.exp (y.1 w ⟨i, by omega⟩ - y.1 w ⟨i + 1, l⟩) ≤ rr (ee y) := by
  have a := exp_real_root_le_prod_one_add (ee y) w (⟨i, by omega⟩ : Fin n)
  have b := le_prod_one _ (T_one (ee y)) (⟨i, by omega⟩ : Fin n)
  rw [← rr_eq_prod_one_add_exp_sub] at b
  have e1 : (ee y).1 w (⟨i, by omega⟩ : Fin n).castSucc = y.1 w ⟨i, by omega⟩ := ee_fst_castSucc y w _
  have e2 : (ee y).1 w (⟨i, by omega⟩ : Fin n).succ = y.1 w ⟨i + 1, l⟩ := by
    have : (⟨i, by omega⟩ : Fin n).succ = (⟨i + 1, l⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [this]; exact ee_fst_castSucc y w _
  rw [e1, e2] at a
  linarith
theorem exp_complex_root_le_rootProduct (y : E K n) (w : CP K) (i : ℕ) (l : i + 1 < n) :
    Real.exp (y.2 w ⟨i, by omega⟩ - y.2 w ⟨i + 1, l⟩) ≤ rr (ee y) := by
  have a := exp_complex_root_le_prod_one_add (ee y) w (⟨i, by omega⟩ : Fin n)
  have b := le_prod_one _ (T_one (ee y)) (⟨i, by omega⟩ : Fin n)
  rw [← rr_eq_prod_one_add_exp_sub] at b
  have e1 : (ee y).2 w (⟨i, by omega⟩ : Fin n).castSucc = y.2 w ⟨i, by omega⟩ := ee_snd_castSucc y w _
  have e2 : (ee y).2 w (⟨i, by omega⟩ : Fin n).succ = y.2 w ⟨i + 1, l⟩ := by
    have : (⟨i, by omega⟩ : Fin n).succ = (⟨i + 1, l⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [this]; exact ee_snd_castSucc y w _
  rw [e1, e2] at a
  linarith
theorem norm_le_of_forall_place_norm_le {x : ArchimedeanCompletionProduct K} {s : ℝ} (h0 : 0 ≤ s) (h1 : ∀ w, ‖x.1 w‖ ≤ s) (h2 : ∀ w, ‖x.2 w‖ ≤ s) : ‖x‖ ≤ s :=
  (Prod.norm_def _).le.trans (max_le ((pi_norm_le_iff_of_nonneg h0).2 h1) ((pi_norm_le_iff_of_nonneg h0).2 h2))
theorem dg1 {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) (i) : dI (a.1 w) i = ‖(a.1 w).val i i‖ := by
  have t : (a.1 w).val.BlockTriangular id := fun x y l =>
    congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) (h x y (ne_of_gt l))
  simpa using LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact t (one_mem _) i
theorem dg2 {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) (i) : dI (a.2 w) i = ‖(a.2 w).val i i‖ := by
  have t : (a.2 w).val.BlockTriangular id := fun x y l =>
    congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) (h x y (ne_of_gt l))
  simpa using LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact t (one_mem _) i
theorem inv1 {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) (j) : ‖(ent a⁻¹ j j).1 w‖ = (dI (a.1 w) j)⁻¹ := by
  have := congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) (RankinSelbergTheory.HeightIntegrability.ent_mul_ent_inv_of_diagonal h j)
  have e : (ent a j j).1 w * (ent a⁻¹ j j).1 w = 1 := this
  rw [dg1 h]
  exact eq_inv_of_mul_eq_one_right (by rw [← norm_mul]; show ‖(ent a j j).1 w * _‖ = 1; rw [e, norm_one])
theorem inv2 {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) (j) : ‖(ent a⁻¹ j j).2 w‖ = (dI (a.2 w) j)⁻¹ := by
  have := congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) (RankinSelbergTheory.HeightIntegrability.ent_mul_ent_inv_of_diagonal h j)
  have e : (ent a j j).2 w * (ent a⁻¹ j j).2 w = 1 := this
  rw [dg2 h]
  exact eq_inv_of_mul_eq_one_right (by rw [← norm_mul]; show ‖(ent a j j).2 w * _‖ = 1; rw [e, norm_one])
theorem root_ent {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (i : ℕ) (l : i + 1 < n) :
    ‖ent a ⟨i, by omega⟩ ⟨i, by omega⟩ * ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖ ≤ rr (ee (lg a)) := by
  have R0 : 0 ≤ rr (ee (lg a)) := zero_le_one.trans (one_le_rootProduct _)
  refine norm_le_of_forall_place_norm_le R0 (fun w => ?_) (fun w => ?_)
  · have := exp_real_root_le_rootProduct (lg a) w i l
    rw [Real.exp_sub, ← dI1, ← dI1] at this
    show ‖(ent a ⟨i, by omega⟩ ⟨i, by omega⟩).1 w * (ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩).1 w‖ ≤ _
    rw [norm_mul, inv1 h, show ‖(ent a ⟨i, by omega⟩ ⟨i, by omega⟩).1 w‖ = dI (a.1 w) ⟨i, by omega⟩ from (dg1 h w _).symm, ← div_eq_mul_inv]
    exact this
  · have := exp_complex_root_le_rootProduct (lg a) w i l
    rw [Real.exp_sub, ← dI2, ← dI2] at this
    show ‖(ent a ⟨i, by omega⟩ ⟨i, by omega⟩).2 w * (ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩).2 w‖ ≤ _
    rw [norm_mul, inv2 h, show ‖(ent a ⟨i, by omega⟩ ⟨i, by omega⟩).2 w‖ = dI (a.2 w) ⟨i, by omega⟩ from (dg2 h w _).symm, ← div_eq_mul_inv]
    exact this
theorem last_ent (hn : 0 < n) {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) : ‖ent a ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩‖ ≤ rr (ee (lg a)) := by
  have R0 : 0 ≤ rr (ee (lg a)) := zero_le_one.trans (one_le_rootProduct _)
  refine norm_le_of_forall_place_norm_le R0 (fun w => ?_) (fun w => ?_)
  · have := coord_le (lg a) (.inl (w, ⟨n - 1, by omega⟩))
    simp only [fl, Sum.elim_inl] at this
    rw [← dI1, dg1 h] at this
    exact this
  · have := coord_le (lg a) (.inr (w, ⟨n - 1, by omega⟩))
    simp only [fl, Sum.elim_inr] at this
    rw [← dI2, dg2 h] at this
    exact this
theorem part2 {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) (r : ℕ) : ∃ x : ℝ, ∀ σ, x < σ → ∃ N : ℕ, ∀ H : ArchimedeanGL₃ K n → ℝ, Measurable H →
    (∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g) → (∀ g, 0 ≤ H g ∧ H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N ≤ ht g ^ r) →
    Integrable (fun h => H h * adI h ^ σ) ν := by
  obtain ⟨R, hR⟩ := RankinSelbergTheory.HeightIntegrability.lint_lt hν
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun σ _ => ⟨0, fun H mH HN HB => ?_⟩⟩
    have sub : ∀ g : ArchimedeanGL₃ K 0, g = 1 := fun g =>
      Prod.ext (funext fun w => Units.ext (Matrix.ext fun i => i.elim0)) (funext fun w => Units.ext (Matrix.ext fun i => i.elim0))
    have mf : Measurable fun h => H h * adI h ^ σ := mH.mul (LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable.pow_const σ)
    refine ⟨mf.aestronglyMeasurable, ?_⟩
    refine hR (fun h => ‖H h * adI h ^ σ‖ₑ) (‖H 1 * adI (1 : ArchimedeanGL₃ K 0) ^ σ‖ * ht (1 : ArchimedeanGL₃ K 0) ^ R) (fun u hu g => by simp only [sub]) fun a ha ha' k hk => ?_
    have := ArchimedeanWhittakerTheory.Ker.ht_pos (1 : ArchimedeanGL₃ K 0)
    rw [sub (a * k⁻¹), sub a, mul_inv_cancel_right₀ (pow_pos this R).ne', ofReal_norm]
  refine ⟨(r + R : ℕ), fun σ hσ => ?_⟩
  obtain ⟨J, C₀, C₀0, hcore⟩ := RankinSelbergTheory.HeightIntegrability.core (K := K) hn (r + R) σ hσ.le
  refine ⟨J, fun H mH HN HB => ?_⟩
  obtain ⟨D, D1, hD⟩ := RankinSelbergTheory.HeightIntegrability.exists_height_inv_le_of_mem_Kc (K := K) (m := n)
  obtain ⟨D₂, hD₂⟩ := (RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact (K := K) (n := n)).bddAbove_image (f := fun k => adI k⁻¹ ^ σ)
    ((LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.comp continuous_inv).rpow_const fun k => .inl (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).ne').continuousOn
  have mf : Measurable fun h => H h * adI h ^ σ := mH.mul (LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable.pow_const σ)
  refine ⟨mf.aestronglyMeasurable, ?_⟩
  refine hR (fun h => ‖H h * adI h ^ σ‖ₑ) (C₀ * D ^ r * D₂) (fun u hu g => ?_) fun a ha ha' k hk => ?_
  · simp only [HN u hu, LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu]
  · have s1 := one_le_rootProduct (ee (lg a))
    set s := rr (ee (lg a)) with hs
    have c1 := hcore a ha ha' s s1 (fun i l => root_ent ha i l) (last_ent hn ha)
    have h0 := ArchimedeanWhittakerTheory.Ker.ht_pos a
    have A0 := LocalIntegrandEulerProduct.archimedeanAbsDet_pos a
    have Hb := HB (a * k⁻¹)
    have er : simpleRootProduct (archimedeanEmbedding n.le_succ (a * k⁻¹)) = s := by
      rw [rootGauge_eq_rootProduct_logIwasawa, lg_emI_eq_ee_lg, lg_mul_of_mem_Kc a (inv_mem_archimedeanMaximalCompact hk)]
    rw [er] at Hb
    have d0 : 0 < D := one_pos.trans_le D1
    have hb : ht (a * k⁻¹) ≤ ht a * D := (ArchimedeanWhittakerTheory.Ker.ht_mul a k⁻¹).trans (mul_le_mul_of_nonneg_left (hD k hk) h0.le)
    have e2 : adI (a * k⁻¹) ^ σ ≤ adI a ^ σ * D₂ := by
      rw [LocalIntegrandEulerProduct.archimedeanAbsDet_mul, Real.mul_rpow A0.le (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD₂ ⟨k, hk, rfl⟩) (by positivity)
    have p0 : 0 ≤ adI (a * k⁻¹) ^ σ := by have := LocalIntegrandEulerProduct.archimedeanAbsDet_pos (a * k⁻¹); positivity
    have D₂0 : 0 ≤ D₂ := by
      have q : 0 ≤ adI (k⁻¹ : ArchimedeanGL₃ K n) ^ σ := by have := LocalIntegrandEulerProduct.archimedeanAbsDet_pos (k⁻¹ : ArchimedeanGL₃ K n); positivity
      exact q.trans (hD₂ ⟨k, hk, rfl⟩)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg (mul_nonneg Hb.1 p0)]
    set h := H (a * k⁻¹) with hh
    have P0 : 0 < s ^ J := pow_pos (by linarith) J
    have U0 : 0 < ht a ^ R := pow_pos h0 R
    have T0 : 0 < ht a ^ r := pow_pos h0 r
    have A1 : 0 < adI a ^ σ := by positivity
    have f1 : h * s ^ J ≤ ht a ^ r * D ^ r := by
      rw [← mul_pow]; exact Hb.2.trans (pow_le_pow_left₀ (ArchimedeanWhittakerTheory.Ker.ht_pos _).le hb r)
    rw [pow_add] at c1
    have f2 : h * adI a ^ σ * ht a ^ R * s ^ J ≤ D ^ r * (C₀ * s ^ J) := by
      calc h * adI a ^ σ * ht a ^ R * s ^ J = (h * s ^ J) * (adI a ^ σ * ht a ^ R) := by ring
        _ ≤ (ht a ^ r * D ^ r) * (adI a ^ σ * ht a ^ R) := mul_le_mul_of_nonneg_right f1 (by positivity)
        _ = D ^ r * (ht a ^ r * ht a ^ R * adI a ^ σ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
    have f3 : h * adI a ^ σ * ht a ^ R ≤ D ^ r * C₀ := by
      refine le_of_mul_le_mul_right ?_ P0
      rw [mul_assoc (D ^ r)]; exact f2
    calc h * adI (a * k⁻¹) ^ σ ≤ h * (adI a ^ σ * D₂) := mul_le_mul_of_nonneg_left e2 Hb.1
      _ = (h * adI a ^ σ * ht a ^ R) * D₂ * (ht a ^ R)⁻¹ := by field_simp
      _ ≤ (D ^ r * C₀) * D₂ * (ht a ^ R)⁻¹ := by gcongr
      _ = C₀ * D ^ r * D₂ * (ht a ^ R)⁻¹ := by ring
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanIwasawaCoordinates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.Lr (dI)
open ArchimedeanWhittakerTheory (ArchimedeanAntidiagonal tI)
open ArchimedeanWhittakerTheory.R (phI simpleRootProduct)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def rv (y : E K m) : E K m := (fun w a => -y.1 w a.rev, fun w a => -y.2 w a.rev)
theorem J_fst (g : ArchimedeanGL₃ K m) (w) : (ArchimedeanAntidiagonal K m * tI g).1 w = SymplecticTransfer.Jn m ℝ * ArchimedeanWhittakerTheory.GodementSections.tr (g.1 w) := by
  have a : (ArchimedeanAntidiagonal K m).1 w = SymplecticTransfer.Jn m ℝ := SymplecticTransfer.map_antidiagonalMatrix _
  rw [Prod.fst_mul, Pi.mul_apply, a, tI, RankinSelbergTheory.L2.inverseTranspose_eq_components]; rfl
theorem J_snd (g : ArchimedeanGL₃ K m) (w) : (ArchimedeanAntidiagonal K m * tI g).2 w = SymplecticTransfer.Jn m ℂ * ArchimedeanWhittakerTheory.GodementSections.tr (g.2 w) := by
  have a : (ArchimedeanAntidiagonal K m).2 w = SymplecticTransfer.Jn m ℂ := SymplecticTransfer.map_antidiagonalMatrix _
  rw [Prod.snd_mul, Pi.mul_apply, a, tI, RankinSelbergTheory.L2.inverseTranspose_eq_components]; rfl
theorem logIwasawa_transposeInv (g : ArchimedeanGL₃ K m) : lg (ArchimedeanAntidiagonal K m * tI g) = rv (lg g) :=
  Prod.ext (funext fun w => funext fun a => by
      show Real.log (dI ((ArchimedeanAntidiagonal K m * tI g).1 w) a) = -Real.log (dI (g.1 w) a.rev)
      rw [J_fst, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_Jn_mul_tr, Real.log_inv])
    (funext fun w => funext fun a => by
      show Real.log (dI ((ArchimedeanAntidiagonal K m * tI g).2 w) a) = -Real.log (dI (g.2 w) a.rev)
      rw [J_snd, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_Jn_mul_tr, Real.log_inv])
theorem cast_rev (a : Fin m) : ((a.rev : ℕ) : ℝ) = (m : ℝ) - 1 - a := by
  have := a.2
  rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
theorem pr_cf_rv_eq_pr_cf_neg_rev (c : ArchimedeanWhittakerTheory.Par K m) (y : E K m) :
    pr (cf c) (rv y) = pr (cf ((fun w i => -c.1 w i.rev, fun w i => -c.2 w i.rev) : ArchimedeanWhittakerTheory.Par K m)) y := by
  rw [pairing_eq_sum_add_sum, pairing_eq_sum_add_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cf, rv, Fin.revPerm_apply, Fin.rev_rev, cast_rev, Complex.neg_re]
    ring
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cf, rv, Fin.revPerm_apply, Fin.rev_rev, cast_rev, Complex.neg_re]
    ring
def fr (y : E K m) (i j : Fin m) : ℝ := if j.val = i.val + 1 then
  (∏ w, (1 + Real.exp (y.1 w i - y.1 w j))) * ∏ w, (1 + Real.exp (y.2 w i - y.2 w j)) else 1
theorem fr_reverse (y : E K m) (i j : Fin m) : fr (rv y) i j = fr y j.rev i.rev := by
  have c : j.val = i.val + 1 ↔ i.rev.val = j.rev.val + 1 := by
    have := i.2; have := j.2
    rw [Fin.val_rev, Fin.val_rev]; omega
  unfold fr
  by_cases h : j.val = i.val + 1
  · rw [if_pos h, if_pos (c.1 h)]
    simp only [rv, neg_sub_neg]
  · rw [if_neg h, if_neg (fun e => h (c.2 e))]
theorem rr_rv_eq_rr (y : E K m) : rr (rv y) = rr y := by
  show ∏ i, ∏ j, fr (rv y) i j = ∏ i, ∏ j, fr y i j
  simp only [fr_reverse]
  calc ∏ i : Fin m, ∏ j : Fin m, fr y j.rev i.rev = ∏ j : Fin m, ∏ i : Fin m, fr y j.rev i.rev := Finset.prod_comm
    _ = ∏ a : Fin m, ∏ i : Fin m, fr y a i.rev := Equiv.prod_comp Fin.revPerm (fun a => ∏ i : Fin m, fr y a i.rev)
    _ = ∏ a : Fin m, ∏ b : Fin m, fr y a b := Finset.prod_congr rfl fun a _ => Equiv.prod_comp Fin.revPerm (fr y a)
theorem part3 (c : ArchimedeanWhittakerTheory.Par K m) (g : ArchimedeanGL₃ K m) :
    phI c (ArchimedeanAntidiagonal K m * tI g) = phI (fun w i => -c.1 w i.rev, fun w i => -c.2 w i.rev) g ∧ simpleRootProduct (ArchimedeanAntidiagonal K m * tI g) = simpleRootProduct g := by
  refine ⟨?_, ?_⟩
  · rw [gauge_eq_exp_pairing_logIwasawa, gauge_eq_exp_pairing_logIwasawa, logIwasawa_transposeInv, pr_cf_rv_eq_pr_cf_neg_rev]
  · rw [rootGauge_eq_rootProduct_logIwasawa, rootGauge_eq_rootProduct_logIwasawa, logIwasawa_transposeInv, rr_rv_eq_rr]
end UnitaryWhittaker.ArchimedeanIwasawaCoordinates
namespace UnitaryWhittaker
theorem absolute_convergence_holds : ArchimedeanWhittakerTheory.R.Conv := fun K _ _ n νs hν =>
  ⟨fun c c' σ h => ArchimedeanIwasawaCoordinates.part1 hν c c' σ h, fun r => ArchimedeanIwasawaCoordinates.part2 hν r, fun m c g => ArchimedeanIwasawaCoordinates.part3 c g⟩
end UnitaryWhittaker
end
end
