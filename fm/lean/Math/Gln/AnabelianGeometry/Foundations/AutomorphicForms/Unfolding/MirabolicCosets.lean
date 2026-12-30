import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def LastRowVector (k : ℕ) (K : Type) [Field K] : Fin (k + 1) → K := Pi.single (Fin.last k) 1

theorem rv_cst_mul (y : Fin k → K) (γ : GL (Fin k) K) (g : Fam ka K k) :
    rv y (cst γ * g) = rv (Matrix.vecMul y γ.val) g := by
  funext i V
  simp [rv, cst, Matrix.vecMul_vecMul]

theorem mir_iff_vecMul_lastRowVector (γ : GL (Fin (k + 1)) K) :
    IsMirabolicMatrix γ ↔ Matrix.vecMul (LastRowVector k K) γ.val = LastRowVector k K := by
  unfold IsMirabolicMatrix LastRowVector
  rw [Matrix.single_one_vecMul]
  constructor
  · intro h; funext b; simp [Matrix.row, h b, Pi.single_apply]
  · intro h b; have := congrFun h b; simpa [Matrix.row, Pi.single_apply] using this

def MirabolicSubgroup (k : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin (k + 1)) K) where
  carrier := {γ | Matrix.vecMul (LastRowVector k K) γ.val = LastRowVector k K}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, ← Matrix.vecMul_vecMul] at *
    rw [ha, hb]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]

theorem mem_mirabolicSubgroup_iff (γ : GL (Fin (k + 1)) K) :
    γ ∈ MirabolicSubgroup k K ↔ Matrix.vecMul (LastRowVector k K) γ.val = LastRowVector k K := Iff.rfl

theorem nk_le_mirabolicSubgroup : UpperUnitriangularSubgroup₂ (k + 1) K ≤ MirabolicSubgroup k K := by
  refine (Subgroup.closure_le _).mpr ?_
  intro n hn
  rw [SetLike.mem_coe, mem_mirabolicSubgroup_iff, ← mir_iff_vecMul_lastRowVector]
  intro b
  rw [hn _ _ (Fin.le_last b)]
  simp only [eq_comm (a := Fin.last k)]

theorem lastRowVector_ne_zero : LastRowVector k K ≠ 0 := by
  intro h; have := congrFun h (Fin.last k); simp [LastRowVector] at this

theorem vecMul_vecMul_inv_cancel (x : Fin (k + 1) → K) (γ : GL (Fin (k + 1)) K) :
    Matrix.vecMul (Matrix.vecMul x γ.val) γ⁻¹.val = x := by
  rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]

theorem vecMul_lastRowVector_ne_zero (γ : GL (Fin (k + 1)) K) : Matrix.vecMul (LastRowVector k K) γ.val ≠ 0 := by
  intro h
  apply lastRowVector_ne_zero (k := k) (K := K)
  rw [← vecMul_vecMul_inv_cancel (LastRowVector k K) γ, h, Matrix.zero_vecMul]

theorem exists_vecMul_lastRowVector_eq (y : Fin (k + 1) → K) (hy : y ≠ 0) :
    ∃ δ : GL (Fin (k + 1)) K, Matrix.vecMul (LastRowVector k K) δ.val = y := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton K _ (LastRowVector k K) lastRowVector_ne_zero).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton K _ y hy))
  have h1 : (LinearEquiv.toSpanNonzeroSingleton K _ (LastRowVector k K) lastRowVector_ne_zero).symm
      ⟨LastRowVector k K, Submodule.mem_span_singleton_self _⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have h2 := hg ⟨LastRowVector k K, Submodule.mem_span_singleton_self _⟩
  rw [LinearEquiv.trans_apply, h1, LinearEquiv.toSpanNonzeroSingleton_one] at h2
  have hge : g (LastRowVector k K) = y := by simpa using h2.symm
  set A := LinearMap.toMatrix' (g : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K))
  set B := LinearMap.toMatrix' (g.symm : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K))
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  refine ⟨⟨A.transpose, B.transpose, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  · show Matrix.vecMul (LastRowVector k K) A.transpose = y
    rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact hge
end PadicSections.G.FunctionFieldLanglands.B2

namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem isAdelicFamily_inv {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := by
  unfold IsAdelicFamily at *
  simpa [Subgroup.inv_mem_iff] using hg

theorem ad_of_kn {N : B.HDiv ka K} {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N h) : IsAdelicFamily h :=
  Set.Finite.subset Set.finite_empty fun V hV => hV (hh V).1

theorem val_inv_dv_eq_transpose (g : Fam ka K k) (V : P ka K) :
    ((dv g V)⁻¹ : GL (Fin k) K).val = (g V).val.transpose := by
  have hd : ((g V)⁻¹.val.transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (g V)⁻¹.isUnit).ne_zero
  have h1 : (dv g V).val = (g V)⁻¹.val.transpose := by
    simp only [dv, gl, dif_pos hd]
    rfl
  rw [Matrix.coe_units_inv, h1, ← Matrix.transpose_nonsing_inv, ← Matrix.coe_units_inv, inv_inv]

def TransposeGL {R : Type} [CommRing R] (M : GL (Fin k) R) : GL (Fin k) R :=
  ⟨M.val.transpose, M⁻¹.val.transpose,
    by rw [← Matrix.transpose_mul, M.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one]⟩

theorem ad_dv_of_ad {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily (dv g) := by
  refine Set.Finite.subset hg fun V hV => ?_
  intro hgV
  apply hV
  obtain ⟨M, hM⟩ := hgV
  rw [← Subgroup.inv_mem_iff]
  refine ⟨TransposeGL M, ?_⟩
  apply Units.ext
  rw [val_inv_dv_eq_transpose, ← hM]
  simp [TransposeGL, Matrix.transpose_map]

theorem rv_eq_mv_inv_dv (y : Fin k → K) (g : Fam ka K k) :
    rv y g = mv (fun V => ((dv g V)⁻¹ : GL (Fin k) K).val) (cV y) := by
  funext i V
  simp only [rv, mv, cV, val_inv_dv_eq_transpose, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem finite_rational_vectors_ne_zero (g : Fam ka K k) (D : B.HDiv ka K)
    (hfin : Finite {y : Fin k → K // InV D (mv (fun V => ((dv g V)⁻¹ : GL (Fin k) K).val) (cV y))})
    (Φ : PlaceIndexedVector ka K (Fin k) → Om) (hs : ∀ y, Φ y ≠ 0 → InV D y) :
    {y : Fin k → K | Φ (rv y g) ≠ 0}.Finite := by
  have : Set.Finite {y : Fin k → K | InV D (mv (fun V => ((dv g V)⁻¹ : GL (Fin k) K).val) (cV y))} :=
    Set.finite_coe_iff.mp hfin
  refine this.subset fun y hy => ?_
  show InV D (mv (fun V => ((dv g V)⁻¹ : GL (Fin k) K).val) (cV y))
  rw [← rv_eq_mv_inv_dv]
  exact hs _ hy

theorem exists_unipotent_out_smul_eq (δ : GL (Fin k) K) (c : GL (Fin k) K ⧸ UpperUnitriangularSubgroup₂ k K) :
    ∃ n ∈ UpperUnitriangularSubgroup₂ k K, Quotient.out (δ • c) = δ * Quotient.out c * n := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ k K) (δ * Quotient.out c)
  refine ⟨n, n.2, ?_⟩
  have : δ • c = ((δ * Quotient.out c : GL (Fin k) K) : GL (Fin k) K ⧸ UpperUnitriangularSubgroup₂ k K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [this, hn]
end PadicSections.G.FunctionFieldLanglands.B2

namespace PadicSections.G.FunctionFieldLanglands.B2

def LastRowOfInvOut {k : ℕ} {K : Type} [Field K] (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) : Fin (k + 1) → K :=
  Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val

theorem mir_mul_out_mul_iff_lastRowOfInvOut_eq {k : ℕ} {K : Type} [Field K] (δ : GL (Fin (k + 1)) K)
    (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) (n : GL (Fin (k + 1)) K) (hn : n ∈ UpperUnitriangularSubgroup₂ (k + 1) K) :
    IsMirabolicMatrix (δ * Quotient.out c * n) ↔ LastRowOfInvOut c = Matrix.vecMul (LastRowVector k K) δ.val := by
  have hne : Matrix.vecMul (LastRowVector k K) n.val = LastRowVector k K := (mem_mirabolicSubgroup_iff n).mp (nk_le_mirabolicSubgroup hn)
  have hni : Matrix.vecMul (LastRowVector k K) n⁻¹.val = LastRowVector k K :=
    (mem_mirabolicSubgroup_iff _).mp (nk_le_mirabolicSubgroup (inv_mem hn))
  rw [mir_iff_vecMul_lastRowVector, Units.val_mul, Units.val_mul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  constructor
  · intro h
    have h2 : Matrix.vecMul (Matrix.vecMul (LastRowVector k K) δ.val) (Quotient.out c).val = LastRowVector k K :=
      calc _ = Matrix.vecMul (Matrix.vecMul (Matrix.vecMul (Matrix.vecMul (LastRowVector k K) δ.val)
              (Quotient.out c).val) n.val) n⁻¹.val := (vecMul_vecMul_inv_cancel _ n).symm
        _ = Matrix.vecMul (LastRowVector k K) n⁻¹.val := by rw [h]
        _ = LastRowVector k K := hni
    unfold LastRowOfInvOut
    calc _ = Matrix.vecMul (Matrix.vecMul (Matrix.vecMul (LastRowVector k K) δ.val) (Quotient.out c).val)
            (Quotient.out c)⁻¹.val := by rw [h2]
      _ = _ := vecMul_vecMul_inv_cancel _ _
  · intro h
    rw [← h]
    unfold LastRowOfInvOut
    have := vecMul_vecMul_inv_cancel (LastRowVector k K) (Quotient.out c)⁻¹
    rw [inv_inv] at this
    rw [this, hne]
end PadicSections.G.FunctionFieldLanglands.B2
