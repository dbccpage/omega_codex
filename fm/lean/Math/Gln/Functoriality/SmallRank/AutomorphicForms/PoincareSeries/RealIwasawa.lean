import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
section
open Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {n : ℕ}

theorem exists_upperTriangular_cholesky_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, j < i → A i j = 0) ∧ Aᵀ * G * A = 1 := by
  have h1 := LDL.diag_eq_lowerInv_conj hG
  have hp : (LDL.diag hG).PosDef := by
    rw [h1]
    exact hG.mul_mul_conjTranspose_same (vecMul_injective_of_invertible _)
  have hd : ∀ i, 0 < LDL.diagEntries hG i := fun i => by
    simpa [LDL.diag] using hp.diag_pos (i := i)
  refine ⟨(LDL.lowerInv hG)ᵀ * diagonal fun i => (√(LDL.diagEntries hG i))⁻¹, fun i j h => ?_, ?_⟩
  · rw [mul_diagonal, transpose_apply, LDL.isLowerTriangular_lowerInv hG (OrderDual.toDual_lt_toDual.2 h), zero_mul]
  · rw [conjTranspose_eq_transpose_of_trivial] at h1
    rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, ← Matrix.mul_assoc (LDL.lowerInv hG),
      ← Matrix.mul_assoc (LDL.lowerInv hG), ← h1, LDL.diag, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have := hd i
    have h2 := Real.mul_self_sqrt this.le
    have h3 := Real.sqrt_pos.2 this
    field_simp; linarith

theorem r_split {R : Type} [Field R] {A : Matrix (Fin n) (Fin n) R} (h : ∀ i j, j < i → A i j = 0)
    (hd : A.det ≠ 0) : ∃ ν t : GL (Fin n) R, UpperUni ν.val ∧ IsDiag' t ∧ (ν * t).val = A := by
  have h0 : ∀ i, A i i ≠ 0 := fun i hi => hd (by
    rw [det_of_isUpperTriangular fun i j hij => h i j hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have ht : (diagonal fun i => A i i).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  have hi : (diagonal fun i => A i i)⁻¹ = diagonal fun i => (A i i)⁻¹ :=
    inv_eq_right_inv (by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp [h0 i])
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hd * (GeneralLinearGroup.mkOfDetNeZero _ ht)⁻¹,
    GeneralLinearGroup.mkOfDetNeZero _ ht, ?_, fun i j hij => diagonal_apply_ne _ hij, ?_⟩
  · have : (GeneralLinearGroup.mkOfDetNeZero A hd *
        (GeneralLinearGroup.mkOfDetNeZero _ ht)⁻¹).val = A * diagonal fun i => (A i i)⁻¹ := by
      rw [← hi]; simp
    rw [this]
    exact ⟨fun i => by simp [h0 i], fun i j hij => by simp [h i j hij]⟩
  · rw [inv_mul_cancel_right]; rfl

theorem r_complete {Q : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ} (h1 : Q * Qᵀ = 1)
    (h2 : Q * J (Fin n) ℝ * Qᵀ = 0) : ∃ k : Mat n ℝ, InRealMaxCompactSp k ∧ k.toRows₂ = Q := by
  have hJ : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ, J (Fin n) ℝ * (J (Fin n) ℝ * X) = -X :=
    fun X => by rw [← Matrix.mul_assoc, J_squared]; simp
  rw [Matrix.mul_assoc] at h2
  refine ⟨fromRows (Q * J (Fin n) ℝ) Q, ⟨?_, ?_⟩, toRows₂_fromRows _ _⟩
  · rw [SymplecticGroup.mem_iff, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
    simp only [transpose_mul, J_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hJ,
      h1, h2, neg_neg]
    simp [J]
  · rw [transpose_fromRows, fromRows_mul_fromCols]
    simp only [transpose_mul, J_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hJ,
      h1, h2, neg_neg]
    simp

theorem r_rows_iso {R : Type} [Field R] {h : Mat n R} (hh : h ∈ Sp n R) :
    h.toRows₂ * J (Fin n) R * h.toRows₂ᵀ = 0 ∧
      h.toRows₂ * (J (Fin n) R * h.toRows₁ᵀ) = 1 := by
  rw [SymplecticGroup.mem_iff, ← fromRows_toRows h, fromRows_mul, transpose_fromRows,
    fromRows_mul_fromCols] at hh
  conv_rhs at hh => rw [J]
  rw [fromBlocks_inj] at hh
  exact ⟨hh.2.2.2, by rw [← Matrix.mul_assoc]; exact hh.2.2.1⟩

theorem iwasawa_real {h : Mat n ℝ} (hh : h ∈ Sp n ℝ) : ∃ (ν t : GL (Fin n) ℝ) (k : Mat n ℝ),
    UpperUni ν.val ∧ IsDiag' t ∧ InRealMaxCompactSp k ∧ h.toRows₂ = ((ν * t)⁻¹).valᵀ * k.toRows₂ := by
  obtain ⟨h0, h1⟩ := r_rows_iso hh
  have hG : (h.toRows₂ * h.toRows₂ᵀ).PosDef := CellEstimates.posDef_of_minor (by rw [h1]; simp)
  obtain ⟨A, hA, e⟩ := exists_upperTriangular_cholesky_of_posDef hG
  have hd : A.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0] at this; simp at this
  obtain ⟨ν, t, hν, ht, e2⟩ := r_split hA hd
  obtain ⟨k, hk, e3⟩ := r_complete (Q := Aᵀ * h.toRows₂)
    (by rw [← e]; simp [transpose_mul, Matrix.mul_assoc])
    (by
      rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (J _ _),
        ← Matrix.mul_assoc h.toRows₂, ← Matrix.mul_assoc h.toRows₂, h0]
      simp)
  refine ⟨ν, t, k, hν, ht, hk, ?_⟩
  rw [e3, ← e2, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]

theorem InRealMaxCompactSp.rows {k : Mat n ℝ} (hk : InRealMaxCompactSp k) : k.toRows₂ * k.toRows₂ᵀ = 1 := by
  have := hk.2
  rw [← fromRows_toRows k, transpose_fromRows, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at this
  exact this.2.2.2

theorem r_wedge {ν t : GL (Fin n) ℝ} (hν : UpperUni ν.val) (ht : IsDiag' t) (k : ℕ) :
    √(CellEstimates.rowsFrom (ν * t).val k * (CellEstimates.rowsFrom (ν * t).val k)ᵀ).det =
      ∏ i : {i : Fin n // k ≤ i.1}, |t.val i i| := by
  have e : ∀ i j, (ν * t).val i j = ν.val i j * t.val j j := fun i j => by
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single j]
    · intro b _ hb; rw [ht b j hb, mul_zero]
    · simp
  set B : Matrix {i : Fin n // k ≤ i.1} {i : Fin n // k ≤ i.1} ℝ :=
    (ν * t).val.submatrix Subtype.val Subtype.val with hB
  have e2 : CellEstimates.rowsFrom (ν * t).val k * (CellEstimates.rowsFrom (ν * t).val k)ᵀ = B * Bᵀ := by
    ext i j
    simp only [mul_apply, CellEstimates.rowsFrom, hB, submatrix_apply, transpose_apply, id]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin n => k ≤ i.1) (by simp)
      (fun l => (ν * t).val i l * (ν * t).val j l), Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · rw [e, hν.2 i l (by have := i.2; rw [Fin.lt_def]; omega)]; simp
  rw [e2, ← CellEstimates.abs_det_eq_sqrt, det_of_isUpperTriangular, Finset.abs_prod]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hB, submatrix_apply, e, hν.1, one_mul]
  · intro i j hij
    rw [hB, submatrix_apply, e, hν.2 i j hij, zero_mul]

theorem r_prod_step (f : Fin n → ℝ) (i : Fin n) :
    ∏ j : {j : Fin n // i.1 ≤ j.1}, f j = f i * ∏ j : {j : Fin n // i.1 + 1 ≤ j.1}, f j := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun j : Fin n => i.1 ≤ j.1) (by simp) f,
    ← Finset.prod_subtype (Finset.univ.filter fun j : Fin n => i.1 + 1 ≤ j.1) (by simp) f,
    ← Finset.prod_insert (by simp)]
  congr 1; ext j; simp [Fin.ext_iff]; omega
end AdelicSymplecticBasics
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem r_lastRows (gL : Mat n F) (T : ℕ) (G : CellEstimates.ArchimedeanComponent₃ F n) (σ : CellEstimates.RPl F) :
    CellEstimates.lastRows gL.toBlocks₂₁ gL.toBlocks₂₂ T G σ = (gL.map σ * scalarLeviMatrix n ℝ T * G σ).toRows₂ := by
  rw [toRows₂_mul', CellEstimates.lastRows]
  congr 1
  ext i (j | j) <;>
    simp [scalarLeviMatrix, toRows₂, mul_apply, Fintype.sum_sum_type, toBlocks₂₁, toBlocks₂₂, one_apply, mul_comm]

theorem r_gram_inv {R : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ} {k : Mat n ℝ} (hk : InRealMaxCompactSp k)
    (u : GL (Fin n) ℝ) (e : R = (u⁻¹).valᵀ * k.toRows₂) : (R * Rᵀ)⁻¹ = u.val * u.valᵀ := by
  refine inv_eq_left_inv ?_
  rw [e, transpose_mul, Matrix.mul_assoc _ k.toRows₂, ← Matrix.mul_assoc k.toRows₂, hk.rows,
    Matrix.one_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc u.valᵀ,
    ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul, Units.mul_inv]

theorem r_tor (gL : Mat n F) (T : ℕ) (G : CellEstimates.ArchimedeanComponent₃ F n) (σ : CellEstimates.RPl F) (a : GL (Fin n) F)
    {ν t : GL (Fin n) ℝ} {k : Mat n ℝ} (hν : UpperUni ν.val) (ht : IsDiag' t) (hk : InRealMaxCompactSp k)
    (e : ((siegelLeviBlockMatrix a * gL).map σ * scalarLeviMatrix n ℝ T * G σ).toRows₂ = ((ν * t)⁻¹).valᵀ * k.toRows₂) (i : Fin n) :
    CellEstimates.realTorusAbs gL.toBlocks₂₁ gL.toBlocks₂₂ T G σ a.val i = |t.val i i| := by
  set a' := GeneralLinearGroup.map σ a with ha'
  have ha : a.val.map σ = a'.val := rfl
  rw [Matrix.map_mul, mM_map_ringHom, Matrix.mul_assoc, Matrix.mul_assoc, lowerRows_siegelLeviMatrix_mul,
    ← Matrix.mul_assoc, ← r_lastRows] at e
  have e2 : CellEstimates.lastRows gL.toBlocks₂₁ gL.toBlocks₂₂ T G σ =
      ((a'⁻¹ * (ν * t))⁻¹).valᵀ * k.toRows₂ := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, transpose_mul, Matrix.mul_assoc, ← e,
      ← Matrix.mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]
  have e3 : ∀ m, CellEstimates.rowsFrom a'.val m * (a'⁻¹ * (ν * t)).val = CellEstimates.rowsFrom (ν * t).val m :=
    fun m => by
      have : (ν * t).val = a'.val * (a'⁻¹ * (ν * t)).val := by
        rw [← Units.val_mul, mul_inv_cancel_left]
      rw [this]; rfl
  have e4 : ∀ m, CellEstimates.wedgeR gL.toBlocks₂₁ gL.toBlocks₂₂ T G σ a.val m =
      ∏ i : {i : Fin n // m ≤ i.1}, |t.val i i| := fun m => by
    rw [CellEstimates.wedgeR, CellEstimates.gram, r_gram_inv hk _ e2, ha, ← Matrix.mul_assoc, e3, Matrix.mul_assoc,
      ← transpose_mul, e3, r_wedge hν ht]
  have h0 : ∀ j, t.val j j ≠ 0 := fun j hj => by
    have := t.det_ne_zero
    rw [det_of_isUpperTriangular fun i j hij => ht i j (ne_of_gt hij)] at this
    exact this (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  rw [CellEstimates.realTorusAbs, e4, e4, r_prod_step (fun j => |t.val j j|) i, mul_div_cancel_right₀]
  exact Finset.prod_ne_zero_iff.2 fun j _ => abs_ne_zero.2 (h0 j)

theorem r_norm_e (hn : 1 ≤ n) {t : GL (Fin n) ℝ} (ht : IsDiag' t) (A : ℝ) :
    (1 + ‖lastBasisVector n ℝ ᵥ* t.val‖) ^ A =
      ∏ i : Fin n, if i.1 + 1 = n then (1 + |t.val i i|) ^ A else 1 := by
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have h : ∀ i : Fin n, i.1 + 1 = n ↔ i = l := fun i => by rw [hl, Fin.ext_iff]; simp; omega
  have e : lastBasisVector n ℝ ᵥ* t.val = Pi.single l (t.val l l) := by
    funext j
    simp only [vecMul, dotProduct, lastBasisVector, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    by_cases hj : j = l
    · simp [hj]
    · rw [Pi.single_eq_of_ne hj, ht l j (Ne.symm hj)]
  simp only [h, Finset.prod_ite_eq', Finset.mem_univ, if_true, e, Pi.norm_single, Real.norm_eq_abs]

theorem r_map_mem {R R' : Type} [Field R] [Field R'] (f : R →+* R') {A : Mat n R}
    (h : A ∈ Sp n R) : A.map f ∈ Sp n R' := SymplecticGroup.map_mem h f

theorem stReal : StReal := by
  intro F _ _ _ S0 n wr κ κ' A' hn hw hκ
  obtain ⟨C, hC⟩ := hw.2 κ' hκ A'
  refine ⟨|C|, abs_nonneg _, fun gL hg T g a w hT => ?_⟩
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hh : (siegelLeviBlockMatrix a * gL).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val ∈ Sp n ℝ :=
    mul_mem (mul_mem (r_map_mem (re w) (mul_mem (mM_mem_symplectic a) hg)) (mT_mem_symplectic hT0)) (g.1 w).2
  obtain ⟨ν, t, k, hν, ht, hk, e⟩ := iwasawa_real hh
  obtain ⟨x, hx, e2⟩ := borel_of_rows hh hk.1 ν t hν e
  have h := hC x t k hx ht hk
  rw [← e2, r_norm_e hn ht] at h
  rw [← ginf_re_eq_val] at e
  have e3 := r_tor gL T (archimedeanComponent₂ g) (re w) a hν ht hk e
  rw [funext e3]
  refine h.trans ?_
  rw [mul_assoc C, mul_assoc C, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.prod_nonneg fun i _ => ?_)).trans
    (le_of_eq ?_)
  · split_ifs <;> positivity
  · congr 1
end AdelicSymplecticBasics
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem r_den (S0 : Finset (Pl F)) {s : Set F} (hs : s.Finite) :
    ∃ e : 𝓞 F, CellEstimates.PrimeTo S0 e ∧ ∀ x ∈ s, (e : F) * x ∈ CellEstimates.SIntegerRing₂ S0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, CellEstimates.primeTo_one, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨e, he, h⟩ := ih
    obtain ⟨D, hD, h'⟩ := CellEstimates.exists_primeTo_den S0 a
    refine ⟨e * D, he.mul hD, fun x hx => ?_⟩
    have : ((e * D : 𝓞 F) : F) = e * D := rfl
    rw [this]
    rcases hx with rfl | hx
    · rw [mul_assoc]; exact mul_mem (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing e) h'
    · rw [mul_comm (e : F), mul_assoc]; exact mul_mem (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing D) (h x hx)

theorem r_int (𝓕 : Frames F S0 n) : ∃ e : 𝓞 F, CellEstimates.PrimeTo S0 e ∧
    ∀ L i j, ∃ a : 𝓞 F, (a : F) = e * 𝓕.g L (Sum.inr i) j := by
  have := 𝓕.fin
  obtain ⟨e, he, h⟩ := r_den S0 (s := ⋃ i, ⋃ v ∈ {v | 𝓕.cls i v ≠ 1},
      Set.range fun jk : Fin n × Fin n => ((𝓕.cls i v)⁻¹).val jk.1 jk.2)
    (Set.finite_iUnion fun i => (𝓕.cls_fin i).biUnion fun v _ => Set.finite_range _)
  refine ⟨e, he, fun L i j => CellEstimates.exists_integer_of_absValue_le_one fun v => ?_⟩
  obtain ⟨b, k, -, hk, e1⟩ := 𝓕.frame L v
  have e2 : 𝓕.g L (Sum.inr i) j =
      ∑ l, ((𝓕.cls (𝓕.cl L) v)⁻¹).val l i * k (Sum.inr l) j := by
    have := congrFun (congrFun (congrArg toRows₂ e1) i) j
    rw [Matrix.mul_assoc, lowerRows_siegelUnipotentMatrix_mul, lowerRows_siegelLeviMatrix_mul] at this
    exact this
  rw [e2, Finset.mul_sum]
  refine CellEstimates.finitePlaceAbs₂_sum_le v _ _ zero_le_one fun l _ => ?_
  rw [← mul_assoc, CellEstimates.finitePlaceAbs₂_mul]
  refine mul_le_one₀ ?_ (CellEstimates.finitePlaceAbs₂_nonneg _ _) (by rw [← norm_toCompletion_eq_finitePlaceAbs]; exact hk.2 _ _)
  by_cases hv : 𝓕.cls (𝓕.cl L) v = 1
  · rw [hv, inv_one, Units.val_one, one_apply]
    split_ifs
    · rw [mul_one]; exact CellEstimates.finitePlaceAbs₂_int_le_one v e
    · rw [mul_zero, CellEstimates.finitePlaceAbs₂_zero]; exact zero_le_one
  · refine (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one _).1 (h _ ?_) v fun hS => hv (𝓕.cls_S0 _ v hS)
    simp only [Set.mem_iUnion]
    exact ⟨𝓕.cl L, v, hv, (l, i), rfl⟩

theorem r_rows {R : Type} (g : Mat n R) : g.toRows₂ = fromCols g.toBlocks₂₁ g.toBlocks₂₂ := by
  ext i (j | j) <;> rfl

theorem scalarLeviMatrix_one {R : Type} [Field R] : scalarLeviMatrix n R 1 = 1 := by simp [scalarLeviMatrix]

theorem r_isSiegelLeviPart (𝓕 : Frames F S0 n) (L : 𝓕.Lag) : ∃ a : SAdicGeneralLinearGroup F S0 n, IsSiegelLeviPart (𝓕.g L) 1 1 a := by
  have h : ∀ w : InfinitePlace F, ∃ (a : GL (Fin n) ℝ) (b : Matrix (Fin n) (Fin n) ℝ) (k : Mat n ℝ),
      b.IsSymm ∧ InRealMaxCompactSp k ∧ (𝓕.g L).map (re w) = siegelUnipotentMatrix b * siegelLeviBlockMatrix a * k := fun w => by
    have hh := r_map_mem (re w) (𝓕.mem L)
    obtain ⟨ν, t, k, -, -, hk, e⟩ := iwasawa_real hh
    obtain ⟨b, hb, e'⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq hh (mul_mem (mM_mem_symplectic (ν * t)) hk.1) (by rw [lowerRows_siegelLeviMatrix_mul, e])
    exact ⟨ν * t, b, k, hb, hk, by rw [Matrix.mul_assoc]; exact e'⟩
  choose a ha using h
  refine ⟨(a, 1), fun w => ?_, fun v => ?_⟩
  · simpa [scalarLeviMatrix_one] using ha w
  · obtain ⟨b, k, hb, hk, e⟩ := 𝓕.frame L v
    rw [𝓕.cls_S0 _ v v.2, siegelLeviMatrix_one, Matrix.mul_one] at e
    refine ⟨b.map (toV v.1), k.map (toV v.1), hb.map _, hk, ?_⟩
    rw [e, Matrix.map_mul, siegelUnipotentMatrix_map]
    simp [scalarLeviMatrix_one, siegelLeviMatrix_one]

theorem r_ht_one : ht (1 : SAdicSymplecticGroup F S0 n) ≤ 1 := by
  have h : matrixEntrySupNorm (1 : Mat n ℝ) ≤ 1 :=
    CellEstimates.Bd.mnorm_le (fun i j => by rw [one_apply]; split_ifs <;> simp) zero_le_one
  refine Real.iSup_le (fun w => ?_) zero_le_one
  simpa using h

theorem r_ht_nonneg (g : SAdicSymplecticGroup F S0 n) : 0 ≤ ht g :=
  Real.iSup_nonneg fun _ => le_max_of_le_left (norm_nonneg _)

theorem r_red (𝓕 : Frames F S0 n) (h : LeviPartRealBound 𝓕) : ∃ C : ℝ, ∀ L (σ : CellEstimates.RPl F),
    (∀ i j, |σ (𝓕.g L (Sum.inr i) j)| ≤ C * hH (𝓕.g L)) ∧
    CellEstimates.entrySupNorm (CellEstimates.gram (𝓕.g L).toBlocks₂₁ (𝓕.g L).toBlocks₂₂ 1 (fun _ => 1) σ)⁻¹ ≤
      (C * hH (𝓕.g L)) ^ 2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨n * |C|, fun L σ => ?_⟩
  obtain ⟨a, ha⟩ := r_isSiegelLeviPart 𝓕 L
  obtain ⟨w, rfl⟩ := re_bij.2 σ
  have hH0 : 0 ≤ hH (𝓕.g L) :=
    Finset.prod_nonneg fun w _ => Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hb : C * (hH (𝓕.g L) * (1 : ℕ) * ht (1 : SAdicSymplecticGroup F S0 n)) ≤ |C| * hH (𝓕.g L) := by
    have := r_ht_nonneg (1 : SAdicSymplecticGroup F S0 n)
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    rw [Nat.cast_one, mul_one]
    exact mul_le_of_le_one_right hH0 r_ht_one
  obtain ⟨h1, h2⟩ := hC L 1 1 a CellEstimates.isPrimeToExceptionalSet_one ha w
  have b1 : CellEstimates.Bd (a.1 w).val (|C| * hH (𝓕.g L)) := (CellEstimates.entries_bounded_entrySupNorm _).mono (h1.trans hb)
  have b2 : CellEstimates.Bd ((a.1 w)⁻¹).val (|C| * hH (𝓕.g L)) := (CellEstimates.entries_bounded_entrySupNorm _).mono (h2.trans hb)
  obtain ⟨b, k, -, hk, e⟩ := ha.1 w
  have e2 := congrArg toRows₂ e
  rw [Matrix.mul_assoc (siegelUnipotentMatrix b), lowerRows_siegelUnipotentMatrix_mul, lowerRows_siegelLeviMatrix_mul] at e2
  have bk : CellEstimates.Bd k.toRows₂ 1 := CellEstimates.bd_of_mul_transpose zero_le_one fun i => by
    rw [hk.rows]; simp
  constructor
  · intro i j
    have := (b2.transpose.mul bk) i j
    rw [← e2] at this
    simpa [scalarLeviMatrix_one, toRows₂, mul_assoc] using this
  · have e3 : CellEstimates.lastRows (𝓕.g L).toBlocks₂₁ (𝓕.g L).toBlocks₂₂ 1 (fun _ => 1) (re w) =
        ((a.1 w)⁻¹).valᵀ * k.toRows₂ := by rw [r_lastRows]; exact e2
    rw [CellEstimates.gram, r_gram_inv hk (a.1 w) e3]
    refine ((b1.mul b1.transpose).mono ?_).mnorm_le (by positivity)
    have : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h3 : 0 ≤ (|C| * hH (𝓕.g L)) ^ 2 := by positivity
    simp only [Fintype.card_fin]
    nlinarith

theorem r_uniq (𝓕 : Frames F S0 n) {L L' : 𝓕.Lag} (a : GL (Fin n) F)
    (h : (𝓕.g L).toRows₂ = a.val * (𝓕.g L').toRows₂) : L = L' :=
  (𝓕.bij _ (𝓕.mem L)).unique ⟨1, by simp⟩ ⟨a, h⟩

theorem stFrames : StFrames := by
  intro F _ _ _ S0 n 𝓕 _ h
  obtain ⟨e, he, hint⟩ := r_int 𝓕
  obtain ⟨C, hC⟩ := r_red 𝓕 h
  refine ⟨{
    c := fun L => (𝓕.g L).toBlocks₂₁
    c' := fun L => (𝓕.g L).toBlocks₂₂
    X := 𝓕.X
    e₁ := e
    Cfr := C
    inj := fun L L' hL => ?_
    symm := fun L => ?_
    rank := fun L => ?_
    cX := by rw [𝓕.gX, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
    c'X := by rw [𝓕.gX, ← fromBlocks_one, toBlocks_fromBlocks₂₂]
    ne_X := fun L hL h0 => hL ?_
    e₁_prime := he
    int := fun L i j => ⟨hint L i _, hint L i _⟩
    red₁ := fun L σ i j => by rw [← height_eq_height_lowerBlocks]; exact ⟨(hC L σ).1 i _, (hC L σ).1 i _⟩
    red₂ := fun L σ => by rw [← height_eq_height_lowerBlocks]; exact (hC L σ).2 }, fun _ => rfl, fun _ => rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hL
    exact r_uniq 𝓕 1 (by rw [r_rows, r_rows, h1, h2]; simp)
  · have := (r_rows_iso (𝓕.mem L)).1
    rw [r_rows, J, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows] at this
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.mul_neg, add_zero,
      Matrix.neg_mul, add_neg_eq_zero] at this
    rw [IsSymm, transpose_mul, transpose_transpose, this]
  · by_contra h0
    push Not at h0
    have := congrArg det (r_rows_iso (𝓕.mem L)).2
    rw [CellEstimates.d_det_mul_sum, r_rows, det_one, Finset.sum_eq_zero] at this
    · exact zero_ne_one this
    · intro s _
      exact mul_eq_zero_of_right _ (h0 s)
  · have h1 := (r_rows_iso (𝓕.mem L)).2
    have hd : (𝓕.g L).toBlocks₂₂.det ≠ 0 := fun hd => by
      rw [r_rows, h0, ← fromRows_toRows (J (Fin n) F * _), fromCols_mul_fromRows, Matrix.zero_mul,
        zero_add] at h1
      have := congrArg det h1
      rw [det_mul, hd] at this
      simp at this
    refine r_uniq 𝓕 (GeneralLinearGroup.mkOfDetNeZero _ hd) ?_
    rw [𝓕.gX, r_rows, r_rows, h0, ← fromBlocks_one, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
      mul_fromCols]
    simp
end AdelicSymplecticBasics
end
end
