import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Poisson.KroneckerMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology Kronecker

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixPoissonSummationKronecker
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

section fld
variable {k : Type} [Field k] {n : ℕ}

lemma inj1 : Function.Injective (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.val) :=
  fun _ _ h => Units.ext (vec_inj h)
lemma vec_transpose_injective : Function.Injective (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.valᵀ) :=
  fun _ _ h => Units.ext (Matrix.transpose_injective (vec_inj h))

lemma exists_det_eq_zero_of_notMem_range_vec (ξ : Fin (n * n) → k) (hξ : ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.val)) :
    ∃ X : Matrix (Fin n) (Fin n) k, MatrixZetaIntegrals.vec X = ξ ∧ X.det = 0 := by
  obtain ⟨X, rfl⟩ := vec_surj ξ
  refine ⟨X, rfl, ?_⟩
  by_contra h0
  exact hξ ⟨GeneralLinearGroup.mkOfDetNeZero X h0, rfl⟩

lemma exists_det_eq_zero_of_notMem_range_vec_transpose (ξ : Fin (n * n) → k) (hξ : ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.valᵀ)) :
    ∃ X : Matrix (Fin n) (Fin n) k, MatrixZetaIntegrals.vec X = ξ ∧ X.det = 0 := by
  obtain ⟨X, rfl⟩ := vec_surj ξ
  refine ⟨X, rfl, ?_⟩
  by_contra h0
  exact hξ ⟨GeneralLinearGroup.mkOfDetNeZero Xᵀ (by rwa [Matrix.det_transpose]), by
    show MatrixZetaIntegrals.vec Xᵀᵀ = _
    rw [Matrix.transpose_transpose]⟩
end fld

section ad
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma rationalVector_vec (X : Matrix (Fin n) (Fin n) k) : ra (MatrixZetaIntegrals.vec X) = MatrixZetaIntegrals.vec (X.map (algebraMap k (Ad k))) := rfl

lemma det_map_algebraMap_eq_zero (X : Matrix (Fin n) (Fin n) k) (h : X.det = 0) : (X.map (algebraMap k (Ad k))).det = 0 := by
  have := (algebraMap k (Ad k)).map_det X
  rw [h, map_zero] at this
  exact this.symm

lemma ideleLogNorm_npow (hln : IdeleLogNormProperties k) (a : (Ad k)ˣ) (m : ℕ) : ln (a ^ m) = m * ln a := by
  have h1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := hln.mul 1 1
    rw [mul_one] at this
    linarith
  induction m with
  | zero => simp [h1]
  | succ m ih => rw [pow_succ, hln.mul, ih]; push_cast; ring

lemma logNormDet_inv₂ (hom : ReductionTheory.OmApi k n) (h : G k n) : lnd h⁻¹ = - lnd h := by
  have h1 : lnd (1 : G k n) = 0 := by
    have := hom.lnd.2.1 1 1
    rw [mul_one] at this
    linarith
  have := hom.lnd.2.1 h⁻¹ h
  rw [inv_mul_cancel, h1] at this
  linarith

lemma lnd_krU_inv_eq_mul_sub (hln : IdeleLogNormProperties k) (hom : ReductionTheory.OmApi k n) (g h : G k n) : lnd (krU h⁻¹ g) = n * (lnd g - lnd h) := by
  have e : lnd (krU h⁻¹ g) = ln (GeneralLinearGroup.det (krU h⁻¹ g)) := rfl
  rw [e, det_kroneckerUnit, hln.mul, ideleLogNorm_npow hln, ideleLogNorm_npow hln]
  have e1 : ln (GeneralLinearGroup.det h⁻¹) = - lnd h := logNormDet_inv₂ hom h
  have e2 : ln (GeneralLinearGroup.det g) = lnd g := rfl
  rw [e1, e2]; ring
end ad

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_poi → MatrixPoissonSummation := by
  intro hln hom hpoi k _ _ _ n Φ v g h hc hs hz hsum
  have E1 : ∀ X : Matrix (Fin n) (Fin n) k, ra (MatrixZetaIntegrals.vec X) ᵥ* (krU h⁻¹ g).val =
      MatrixZetaIntegrals.vec (h⁻¹.val * X.map (algebraMap k (Ad k)) * g.val) := fun X => by
    rw [rationalVector_vec]; exact vec_vecMul_kroneckerMatrix _ _ _
  have E2 : ∀ X : Matrix (Fin n) (Fin n) k, (krU h⁻¹ g).inv *ᵥ ra (MatrixZetaIntegrals.vec X) =
      MatrixZetaIntegrals.vec (g⁻¹.val * (X.map (algebraMap k (Ad k)))ᵀ * h.val)ᵀ := fun X => by
    rw [rationalVector_vec]
    have : (krU h⁻¹ g).inv = kr h.val g⁻¹.val := by
      show kr (h⁻¹)⁻¹.val g⁻¹.val = _
      rw [inv_inv]
    rw [this]; exact kroneckerMatrix_mulVec_vec _ _ _
  have Z1 : ∀ ξ : Fin (n * n) → k, ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.val) →
      Φ (ra ξ ᵥ* (krU h⁻¹ g).val) = 0 := by
    intro ξ hξ
    obtain ⟨X, rfl, h0⟩ := exists_det_eq_zero_of_notMem_range_vec ξ hξ
    rw [E1]
    refine (hz _ ?_).1
    rw [Matrix.det_mul, Matrix.det_mul, det_map_algebraMap_eq_zero X h0]; simp
  have Z2 : ∀ ξ : Fin (n * n) → k, ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.valᵀ) →
      ft Φ ((krU h⁻¹ g).inv *ᵥ ra ξ) = 0 := by
    intro ξ hξ
    obtain ⟨X, rfl, h0⟩ := exists_det_eq_zero_of_notMem_range_vec_transpose ξ hξ
    rw [E2]
    refine (hz _ ?_).2
    rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_algebraMap_eq_zero X h0]; simp
  have T2 : ∀ γ : GL (Fin n) k, (krU h⁻¹ g).inv *ᵥ ra (MatrixZetaIntegrals.vec γ.valᵀ) = MatrixZetaIntegrals.vec (g⁻¹ * rat γ * h).valᵀ := by
    intro γ
    rw [E2, Matrix.transpose_map, Matrix.transpose_transpose]; rfl
  have T1 : ∀ γ : GL (Fin n) k, ra (MatrixZetaIntegrals.vec γ.val) ᵥ* (krU h⁻¹ g).val = MatrixZetaIntegrals.vec (h⁻¹ * rat γ * g).val := by
    intro γ
    rw [E1]; rfl
  have S2 : Summable (fun ξ : Fin (n * n) → k => ‖ft Φ ((krU h⁻¹ g).inv *ᵥ ra ξ)‖) := by
    refine (vec_transpose_injective.summable_iff (fun ξ hξ => by rw [Z2 ξ hξ, norm_zero])).1 ?_
    refine hsum.congr fun γ => ?_
    simp only [Function.comp, T2]
  obtain ⟨-, H⟩ := hpoi k (n * n) Φ (krU h⁻¹ g) hc hs S2
  rw [← inj1.tsum_eq (fun ξ hξ => by by_contra hn; exact hξ (Z1 ξ hn)),
    ← vec_transpose_injective.tsum_eq (fun ξ hξ => by by_contra hn; exact hξ (Z2 ξ hn))] at H
  simp only [T1, T2] at H
  rw [H, lnd_krU_inv_eq_mul_sub (hln k) (hom k n)]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast; ring

end GeneralLinearForms.Proofs₂.MatrixPoissonSummationKronecker
