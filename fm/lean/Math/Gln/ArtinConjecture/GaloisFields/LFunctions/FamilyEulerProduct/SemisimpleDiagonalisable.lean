import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.TensorData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.TensorLinearAlgebra
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
open scoped Classical Kronecker
namespace ArtinGaloisProofs.TensorFunctionalEquation

section diag
variable {n : ℕ}

theorem exists_eigenbasis (M : Matrix (Fin n) (Fin n) ℂ) (hM : Module.End.IsSemisimple M.mulVecLin) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ), ∀ i, M *ᵥ b i = d i • b i := by
  have hint : DirectSum.IsInternal (fun μ : ℂ => Module.End.eigenspace M.mulVecLin μ) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨Module.End.eigenspaces_iSupIndep M.mulVecLin, hM.iSup_eigenspace_eq_top⟩
  let v := fun μ : ℂ => Module.finBasis ℂ (Module.End.eigenspace M.mulVecLin μ)
  let b := hint.collectedBasis v
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨b.reindex e, fun i => (e.symm i).1, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  have hmem := (v (e.symm i).1 (e.symm i).2).2
  rw [hint.collectedBasis_coe]
  have := Module.End.mem_eigenspace_iff.1 hmem
  simpa using this

end diag
section detR
variable {E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

def restrictedDet (g : E →ₗ[ℂ] E) (W : Submodule ℂ E) : ℂ :=
  if h : ∀ v ∈ W, g v ∈ W then LinearMap.det (g.restrict h) else 0

theorem detOn_eq_restrictedDet {n : ℕ} (A : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) : LocalCorrespondence.detOn A S = restrictedDet A.mulVecLin S := rfl

theorem restrictedDet_conj (f : E ≃ₗ[ℂ] E') (g : E →ₗ[ℂ] E) (g' : E' →ₗ[ℂ] E') (h : ∀ v, f (g v) = g' (f v))
    (W : Submodule ℂ E) : restrictedDet g W = restrictedDet g' (W.map f.toLinearMap) := by
  have e : (∀ a ∈ W, g a ∈ W) ↔ ∀ a ∈ W.map f.toLinearMap, g' a ∈ W.map f.toLinearMap := by
    constructor
    · rintro hA _ ⟨a, ha, rfl⟩
      exact ⟨_, hA a ha, h a⟩
    · intro hB a ha
      obtain ⟨b, hb, he⟩ := hB _ ⟨a, ha, rfl⟩
      have : b = g a := f.injective (he.trans (h a).symm)
      exact this ▸ hb
  unfold restrictedDet
  by_cases hA : ∀ a ∈ W, g a ∈ W
  · rw [dif_pos hA, dif_pos (e.1 hA), ← LinearMap.det_conj _ (f.submoduleMap W)]
    refine congrArg LinearMap.det (LinearMap.ext fun b => Subtype.ext ?_)
    show f (g ((f.submoduleMap W).symm b : W)) = g' b
    rw [h]
    congr 1
    exact f.apply_symm_apply _
  · rw [dif_neg hA, dif_neg (mt e.2 hA)]

theorem restrictedDet_congr (g g' : E →ₗ[ℂ] E) (W : Submodule ℂ E) (h : ∀ v ∈ W, g v = g' v) : restrictedDet g W = restrictedDet g' W := by
  unfold restrictedDet
  by_cases hA : ∀ v ∈ W, g v ∈ W
  · have hB : ∀ v ∈ W, g' v ∈ W := fun v hv => h v hv ▸ hA v hv
    rw [dif_pos hA, dif_pos hB]
    congr 1
    ext v
    exact congrArg Subtype.val (Subtype.ext (h v v.2))
  · rw [dif_neg hA, dif_neg (fun hB => hA fun v hv => (h v hv).symm ▸ hB v hv)]
end detR

section block
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def InvariantRowsSubmodule (V' : LocalCorrespondence.WD x m) (n : ℕ) : Submodule ℂ (Fin n × Fin m → ℂ) where
  carrier := {v | ∀ i, (fun j => v (i, j)) ∈ V'.inertiaInvariantsKerMonodromy}
  add_mem' {a b} ha hb i := by
    have := V'.inertiaInvariantsKerMonodromy.add_mem (ha i) (hb i)
    simpa [Pi.add_def] using this
  zero_mem' i := V'.inertiaInvariantsKerMonodromy.zero_mem
  smul_mem' c a ha i := by
    have := V'.inertiaInvariantsKerMonodromy.smul_mem c (ha i)
    simpa [Pi.smul_def] using this

theorem kron_diag_apply (d : Fin n → ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (v : Fin n × Fin m → ℂ)
    (i : Fin n) (j : Fin m) :
    ((1 - z • (Matrix.diagonal d ⊗ₖ B)) *ᵥ v) (i, j) = ((1 - (z * d i) • B) *ᵥ fun j' => v (i, j')) j := by
  have key : ((Matrix.diagonal d ⊗ₖ B) *ᵥ v) (i, j) = d i * (B *ᵥ fun j' => v (i, j')) j := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, key]
  ring

theorem restrictedDet_diagonal_kronecker (V' : LocalCorrespondence.WD x m) (d : Fin n → ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (hB : ∀ u ∈ V'.inertiaInvariantsKerMonodromy, B *ᵥ u ∈ V'.inertiaInvariantsKerMonodromy) :
    restrictedDet (1 - z • (Matrix.diagonal d ⊗ₖ B)).mulVecLin (InvariantRowsSubmodule V' n) = ∏ i, LocalCorrespondence.detOn (1 - (z * d i) • B) V'.inertiaInvariantsKerMonodromy := by
  have hBi : ∀ i, ∀ u ∈ V'.inertiaInvariantsKerMonodromy, (1 - (z * d i) • B).mulVecLin u ∈ V'.inertiaInvariantsKerMonodromy := by
    intro i u hu
    show (1 - (z * d i) • B) *ᵥ u ∈ V'.inertiaInvariantsKerMonodromy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V'.inertiaInvariantsKerMonodromy.sub_mem hu (V'.inertiaInvariantsKerMonodromy.smul_mem _ (hB u hu))
  have hst : ∀ v ∈ InvariantRowsSubmodule V' n, (1 - z • (Matrix.diagonal d ⊗ₖ B)).mulVecLin v ∈ InvariantRowsSubmodule V' n := by
    intro v hv i
    have : (fun j => ((1 - z • (Matrix.diagonal d ⊗ₖ B)) *ᵥ v) (i, j)) =
        (1 - (z * d i) • B) *ᵥ fun j' => v (i, j') := funext fun j => kron_diag_apply d B z v i j
    show (fun j => ((1 - z • (Matrix.diagonal d ⊗ₖ B)) *ᵥ v) (i, j)) ∈ V'.inertiaInvariantsKerMonodromy
    rw [this]
    exact hBi i _ (hv i)
  unfold restrictedDet
  rw [dif_pos hst]
  simp only [detOn_eq_restrictedDet, restrictedDet, dif_pos (hBi _)]
  let g : ∀ i, V'.inertiaInvariantsKerMonodromy →ₗ[ℂ] V'.inertiaInvariantsKerMonodromy := fun i => (1 - (z * d i) • B).mulVecLin.restrict (hBi i)
  let E : InvariantRowsSubmodule V' n ≃ₗ[ℂ] (Fin n → V'.inertiaInvariantsKerMonodromy) :=
    { toFun := fun v i => ⟨fun j => v.1 (i, j), v.2 i⟩
      invFun := fun c => ⟨fun p => (c p.1).1 p.2, fun i => by simpa using (c i).2⟩
      map_add' := fun a b => by funext i; ext j; rfl
      map_smul' := fun c a => by funext i; ext j; rfl
      left_inv := fun v => by ext p; rfl
      right_inv := fun c => by funext i; ext j; rfl }
  rw [← LinearMap.det_pi, ← LinearMap.det_conj _ E]
  congr 1
  refine LinearMap.ext fun c => ?_
  funext i
  ext j
  show ((1 - z • (Matrix.diagonal d ⊗ₖ B)) *ᵥ fun p => (c p.1).1 p.2) (i, j) = _
  rw [kron_diag_apply]
  rfl
end block

section UnramifiedTensor
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem unr_rho {V : LocalCorrespondence.WD x n} (hV : V.Unr) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 := by
  have h : ∀ v : Fin n → ℂ, (V.ρ w - 1) *ᵥ v = 0 := by
    intro v
    have hv : v ∈ V.inv := by rw [hV.2]; trivial
    have := Submodule.mem_iInf _ |>.1 hv w
    have := (Submodule.mem_iInf _).1 this hw
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simpa using this
  have : V.ρ w - 1 = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, h v, map_zero, LinearMap.zero_apply]
  exact sub_eq_zero.1 this

theorem kron_one_apply (X : Matrix (Fin m) (Fin m) ℂ) (v : Fin n × Fin m → ℂ) (i : Fin n) (j : Fin m) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ X) *ᵥ v) (i, j) = (X *ᵥ fun j' => v (i, j')) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem mem_inertiaInvariantsKerN_iff {V' : LocalCorrespondence.WD x m} {y : Fin m → ℂ} :
    y ∈ V'.inertiaInvariantsKerMonodromy ↔ (∀ w, LocalCorrespondence.LF.deg w = 0 → V'.ρ w *ᵥ y = y) ∧ V'.N *ᵥ y = 0 := by
  simp only [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, LocalCorrespondence.WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

end UnramifiedTensor

end ArtinGaloisProofs.TensorFunctionalEquation
