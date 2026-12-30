import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem abs_re (w : InfinitePlace F) (x : F) : |re w x| = w x := by
  rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal _ x
theorem re_bij : Function.Bijective (re : InfinitePlace F → CellEstimates.RPl F) := by
  constructor
  · intro w w' h
    ext x; rw [← abs_re, ← abs_re, h]
  · intro σ
    have hr : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
      rw [ComplexEmbedding.isReal_iff]; ext x; simp
    refine ⟨InfinitePlace.mk (Complex.ofRealHom.comp σ), ?_⟩
    ext x
    apply Complex.ofReal_injective
    rw [re, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hr]
    rfl
def plE (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : InfinitePlace F ≃ CellEstimates.RPl F :=
  Equiv.ofBijective re re_bij
theorem placeEquiv_apply_eq_realEmbedding (w : InfinitePlace F) : plE F w = re w := rfl
theorem re_symm (σ : CellEstimates.RPl F) : re ((plE F).symm σ) = σ := (plE F).apply_symm_apply σ
theorem symm_re (w : InfinitePlace F) : (plE F).symm (re w) = w := (plE F).symm_apply_apply w
theorem toCompletion_eq_finitePlace_embedding (v : Pl F) : toV v = FinitePlace.embedding v := rfl
theorem absv_eq_fun_absv (v : Pl F) (x : F) : finitePlaceNormalisedAbs v x = CellEstimates.finitePlaceAbs₂ v x := (CellEstimates.finitePlaceAbs_eq_norm_embedding v x).symm
theorem norm_toCompletion_eq_finitePlaceAbs (v : Pl F) (x : F) : ‖toV v x‖ = CellEstimates.finitePlaceAbs₂ v x := absv_eq_fun_absv v x
theorem finiteAbsAway_eq_finiteAbsOutside (x : F) : finiteAbsAway S0 x = CellEstimates.finiteAbsOutside S0 x := by
  unfold finiteAbsAway CellEstimates.finiteAbsOutside
  simp only [absv_eq_fun_absv]
  exact finprod_subtype_eq_finprod_cond (f := fun v => CellEstimates.finitePlaceAbs₂ v x) (fun v => v ∉ S0)
theorem absR_eq {a : 𝓞 F} (h : PrimeTo S0 a) : absR S0 (a : F) = CellEstimates.nrm a := by
  have h' : CellEstimates.PrimeTo S0 a := h
  rw [absR, Finset.prod_eq_one (s := S0) fun v hv => by rw [absv_eq_fun_absv]; exact h'.absValue_eq_one_of_primeTo hv, mul_one,
    CellEstimates.nrm_eq_prod]
  exact Fintype.prod_equiv (plE F) _ _ fun w => (abs_re w _).symm
theorem absR_nat {T : ℕ} (h : IsPrimeToPlaces S0 T) : absR S0 (T : F) = (T : ℝ) ^ Module.finrank ℚ F := by
  rw [← CellEstimates.nrm_natCast, ← absR_eq h]; simp
theorem height_eq_height_lowerBlocks (g : Mat n F) : hH g = CellEstimates.htH g.toBlocks₂₁ g.toBlocks₂₂ := by
  refine Fintype.prod_equiv (plE F) _ _ fun w => iSup_congr fun s => ?_
  rw [placeEquiv_apply_eq_realEmbedding, abs_re, pl, CellEstimates.minor]; congr 2
  ext i j; cases h : s j <;> simp [h, toBlocks₂₁, toBlocks₂₂]

def archimedeanComponent₂ (g : SAdicSymplecticGroup F S0 n) : CellEstimates.ArchimedeanComponent₃ F n := fun σ => (g.1 ((plE F).symm σ)).val
theorem ginf_re_eq_val (g : SAdicSymplecticGroup F S0 n) (w : InfinitePlace F) : archimedeanComponent₂ g (re w) = (g.1 w).val := by
  rw [archimedeanComponent₂, symm_re]
def Compat (𝓕 : Frames F S0 n) (fr : CellEstimates.Frames S0 n 𝓕.Lag) : Prop :=
  (∀ L, fr.c L = (𝓕.g L).toBlocks₂₁) ∧ (∀ L, fr.c' L = (𝓕.g L).toBlocks₂₂) ∧ fr.X = 𝓕.X

section mats
variable {R : Type} [Field R]
theorem mM_mem_symplectic (a : GL (Fin n) R) : siegelLeviBlockMatrix a ∈ Sp n R := by
  rw [SymplecticGroup.mem_iff, siegelLeviBlockMatrix, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [← transpose_mul]
theorem nM_mem_symplectic_of_isSymm {b : Matrix (Fin n) (Fin n) R} (hb : b.IsSymm) : siegelUnipotentMatrix b ∈ Sp n R := by
  rw [SymplecticGroup.mem_iff, siegelUnipotentMatrix, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [hb.eq]
theorem mT_mem_symplectic {T : ℕ} (hT : (T : R) ≠ 0) : scalarLeviMatrix n R T ∈ Sp n R := by
  rw [SymplecticGroup.mem_iff, scalarLeviMatrix, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [smul_smul, hT]
theorem siegelLeviMatrix_mul (a b : GL (Fin n) R) : siegelLeviBlockMatrix (a * b) = siegelLeviBlockMatrix a * siegelLeviBlockMatrix b := by
  simp [siegelLeviBlockMatrix, fromBlocks_multiply, transpose_mul]
theorem siegelLeviMatrix_one : siegelLeviBlockMatrix (1 : GL (Fin n) R) = 1 := by simp [siegelLeviBlockMatrix]
theorem mM_map_ringHom {R' : Type} [Field R'] (f : R →+* R') (a : GL (Fin n) R) :
    (siegelLeviBlockMatrix a).map f = siegelLeviBlockMatrix (Matrix.GeneralLinearGroup.map f a) := by
  rw [siegelLeviBlockMatrix, siegelLeviBlockMatrix, fromBlocks_map, ← map_inv]
  simp only [Matrix.map_zero _ (map_zero f)]
  rfl
theorem siegelUnipotentMatrix_map {R' : Type} [Field R'] (f : R →+* R') (b : Matrix (Fin n) (Fin n) R) :
    (siegelUnipotentMatrix b).map f = siegelUnipotentMatrix (b.map f) := by
  simp [siegelUnipotentMatrix, fromBlocks_map]
theorem MemMaximalUnipotent.mem {x : Mat n R} (h : MemMaximalUnipotent x) : x ∈ Sp n R := by
  obtain ⟨ν, b, -, hb, rfl⟩ := h
  exact mul_mem (mM_mem_symplectic ν) (nM_mem_symplectic_of_isSymm hb)
theorem nM_mul_mM_eq_mM_mul_nM (a : GL (Fin n) R) (b : Matrix (Fin n) (Fin n) R) :
    siegelUnipotentMatrix b * siegelLeviBlockMatrix a = siegelLeviBlockMatrix a * siegelUnipotentMatrix ((a⁻¹).val * b * (a⁻¹).valᵀ) := by
  simp [siegelLeviBlockMatrix, siegelUnipotentMatrix, fromBlocks_multiply, ← Matrix.mul_assoc]
theorem toRows₂_mul' (A B : Mat n R) : (A * B).toRows₂ = A.toRows₂ * B := rfl
theorem lowerRows_siegelLeviMatrix_mul (a : GL (Fin n) R) (k : Mat n R) :
    (siegelLeviBlockMatrix a * k).toRows₂ = (a⁻¹).valᵀ * k.toRows₂ := by
  ext i j; simp [siegelLeviBlockMatrix, toRows₂, mul_apply, Fintype.sum_sum_type]
theorem lowerRows_siegelUnipotentMatrix_mul (b : Matrix (Fin n) (Fin n) R) (k : Mat n R) :
    (siegelUnipotentMatrix b * k).toRows₂ = k.toRows₂ := by
  ext i j; simp [siegelUnipotentMatrix, toRows₂, mul_apply, Fintype.sum_sum_type, one_apply]
theorem exists_eq_siegelUnipotent_mul_of_lowerRows_eq {h k : Mat n R} (hh : h ∈ Sp n R) (hk : k ∈ Sp n R)
    (e : h.toRows₂ = k.toRows₂) : ∃ b : Matrix (Fin n) (Fin n) R, b.IsSymm ∧ h = siegelUnipotentMatrix b * k := by
  have hu := SymplecticGroup.symplectic_det hk
  have hm : h * k⁻¹ ∈ Sp n R := by
    have := ((⟨h, hh⟩ : Sp n R) * (⟨k, hk⟩ : Sp n R)⁻¹).2
    rwa [Submonoid.coe_mul, SymplecticGroup.coe_inv'] at this
  have e2 : (h * k⁻¹).toRows₂ = (1 : Mat n R).toRows₂ := by
    rw [toRows₂_mul', e, ← toRows₂_mul', mul_nonsing_inv _ hu]
  have e3 : h * k⁻¹ = fromBlocks (h * k⁻¹).toBlocks₁₁ (h * k⁻¹).toBlocks₁₂ 0 1 := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simpa [toRows₂] using congrFun (congrFun e2 i) (Sum.inl j)
    · simpa [toRows₂, one_apply] using congrFun (congrFun e2 i) (Sum.inr j)
  generalize (h * k⁻¹).toBlocks₁₁ = A at e3
  generalize (h * k⁻¹).toBlocks₁₂ = b at e3
  rw [e3, SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at hm
  obtain ⟨h1, h2, -, -⟩ := hm
  have hA : A = 1 := by simpa using h2
  subst hA
  refine ⟨b, ?_, ?_⟩
  · have : b = bᵀ := by simpa [add_neg_eq_zero] using h1
    exact this.symm
  · rw [siegelUnipotentMatrix, ← e3, nonsing_inv_mul_cancel_right _ _ hu]
theorem borel_of_rows {h k : Mat n R} (hh : h ∈ Sp n R) (hk : k ∈ Sp n R) (ν t : GL (Fin n) R)
    (hν : UpperUni ν.val) (e : h.toRows₂ = ((ν * t)⁻¹).valᵀ * k.toRows₂) :
    ∃ x, MemMaximalUnipotent x ∧ h = x * siegelLeviBlockMatrix t * k := by
  obtain ⟨b, hb, e'⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq hh (mul_mem (mM_mem_symplectic (ν * t)) hk) (by rw [lowerRows_siegelLeviMatrix_mul, e])
  refine ⟨siegelLeviBlockMatrix ν * siegelUnipotentMatrix ((ν⁻¹).val * b * (ν⁻¹).valᵀ), ⟨ν, _, hν, ?_, rfl⟩, ?_⟩
  · simp [IsSymm, transpose_mul, hb.eq, Matrix.mul_assoc]
  · rw [← nM_mul_mM_eq_mM_mul_nM, e', siegelLeviMatrix_mul]; simp only [Matrix.mul_assoc]
end mats
end AdelicSymplecticBasics
